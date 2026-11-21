// ConvictionEnemyUpgrades - Ultimate ASI Loader plugin for Splinter Cell: Conviction (PC, Conviction_game.exe
// retail 1.04 and the Ubisoft Connect 2015 build; addresses in comments are retail).
//
// Guards' guns get weapon attachments, more of them the further you are in the campaign. In retail only
// the player's guns ever get attachments: GiveTo applies the P.E.C. profile for a player owner and does
// nothing for an NPC. With this plugin:
//   - Every gun a guard is equipped with gets N attachments from its own supported list (weapontuning.ini
//     m_SupportedUpgrades), picked in the INI's Order. N goes from FirstMission (story map 01) to
//     LastMission (map 11); co-op story maps C01..C05 ramp the same way; other maps use OtherMaps. The
//     fraction gives the chance of one more (1.4 = 60 % get 1, 40 % get 2).
//   - Guards that arrive later than LateAfter seconds into a level (reinforcements, later areas) get
//     LateBonus more.
//   - Guards' bullets use the player's gun damage (PlayerDamage=1): the gun's ammo damage with its range
//     falloff, so hollow-point ammo hits harder and scopes / match-grade ammo reach further, as for you.
//     Retail NPC damage comes from m_NPCBulletDamage* (weapontuning_npc) and ignores attachments.
//   - Suppressor, laser sight and extended magazine work through the game's own code.
//   - A gun taken off a guard keeps the guard's attachments (GiveTo reattaches existing instances).
//
// How the game does it (Conviction_game.exe, image base 0x400000; thiscall, ecx = the weapon):
//   0x55D631  AEPawn equip(item, attach, bone), ret 0xC: 0x55D3C8 sets the item's owner and attaches it,
//             then a weapon becomes the pawn's current one (+0x664). Guards get their guns here (from
//             0x4BFEC1 and 0x4D978E); GiveTo 0x53F53C is only used for players. Entry hooked (6-byte
//             prologue moved to a trampoline, or chained onto another module's jmp); the gun is
//             upgraded after the original, once per gun (serial +0xE18, set at begin-play 0x5427C4).
//   0x5427C4  Weapon begin-play: serial, then vtable +0x72C 0x5413D2 sizes the slot array to the list.
//   0x53EC45  Spawn the supported upgrade at index (level +0x134 vtable +0xA4) and attach it (0x53EC0A:
//             slot +0xDA0, mesh 0x53D6AD, upgrade vtable +0x6CC on-attach). Returns 0 if not attached.
//   +0xD90/+0xD94 supported upgrade classes; class +0x1C0 = default object (its RTTI name = the class).
//   0x53E593  Bullet damage (ebx = weapon). 0x53E5CA tests the shooter for AI (pawn +0x68 & 0x14000):
//             AI -> 0x53E697 (weapon vtable +0x6EC(distance), the NPC table); else 0x53E5D6, the player
//             formula (0x53D9E5 range, 0x53D8F5 ammo damage, +0x850 scale; weapon fields only). The jne
//             at 0x53E5D0 is redirected: a guard's gun takes the player formula. Only the amount
//             changes; the damage type later still sees the AI shooter.
//
// Co-op / online: attachments change damage, so in a networked session the plugin is off unless
// [Upgrades] Coop=1 (Conviction.Sync gives the guest the host's settings). Every choice comes from the
// simulation: the session's map name, each gun's serial and level time (LevelInfo TimeSeconds); never the PC clock or RNG. Its own INI watcher is off while networked.
//
// Every address is checked against its expected bytes first; on any mismatch nothing is patched.

#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include "scc.h"

using scc::g_log;
using scc::g_ini;
using scc::IsGameProcess;
using scc::OpenLog;
using scc::Log;
using scc::IniTime;
using scc::CheckBytes;
using scc::ReadFloat;
using scc::WriteCode;

namespace {

// ---------------------------------------------------------------------------------------------
// Game addresses: scc::VA(retail 1.04, Ubisoft Connect 2015), 0 on any other build
// ---------------------------------------------------------------------------------------------
const DWORD FN_Equip = scc::VA(0x0055D631, 0x0055DCFD);          // AEPawn equip(item, attach, bone), ret 0xC
const DWORD FN_EquipBody = scc::VA(0x0055D637, 0x0055DD03);      // after the 6-byte prologue
const DWORD FN_SpawnUpgrade = scc::VA(0x0053EC45, 0x0053F374);
const DWORD JNE_NpcDamage = scc::VA(0x0053E5D0, 0x0053ECFF);    // 0F 85 -> 0x53E697 (NPC table)
DWORD g_npcDamage = scc::VA(0x0053E697, 0x0053EDC6);            // the jne's target: NPC table
DWORD g_playerDamage = scc::VA(0x0053E5D6, 0x0053ED05);         // after the jne: player formula
const DWORD G_NetSession = scc::VA(0x0142DFC4, 0x0142F084);      // != 0: networked lockstep session
const DWORD VA_Session = scc::VA(0x0142DFB8, 0x0142F078);        // Session* g_pSession
const DWORD FN_SessionGetInt = scc::VA(0x00845154, 0x00845338);  // int __thiscall Session::GetInt(int idx); 0 = map id
const DWORD FN_MapList = scc::VA(0x004ED6C8, 0x004EDAA7);        // MapList* __cdecl() (singleton)
const DWORD FN_MapListFind = scc::VA(0x008554CB, 0x00855770);    // MapEntry* __thiscall(MapList*, int id)
constexpr DWORD MAP_Name = 0x44;                // FString {char* data, int num, int max}

constexpr DWORD W_Owner = 0x7C;
constexpr DWORD W_Serial = 0xE18;              // set at begin-play from a game-wide counter
constexpr DWORD W_Supported = 0xD90;
constexpr DWORD W_SupportedCount = 0xD94;
constexpr DWORD W_Upgrades = 0xDA0;
constexpr DWORD W_UpgradeCount = 0xDA4;
constexpr DWORD CLS_Default = 0x1C0;
constexpr DWORD A_Flags64 = 0x64;               // bit 0x100000: player pawn
constexpr DWORD A_Flags68 = 0x68;               // & 0x14000: AI pawn
constexpr DWORD A_Level = 0x130;                // actor -> LevelInfo
constexpr DWORD LI_TimeSeconds = 0x688;         // float, level time (the same on both co-op PCs)

const BYTE kEquipPrologue[6] = {0x53, 0x8B, 0x5C, 0x24, 0x08, 0x56};  // push ebx; mov ebx,[esp+8]; push esi

// Expected bytes at each address. ubi / ubiHex: the Ubisoft Connect address, and its bytes where they
// differ from retail (null = the same bytes).
struct Sig {
    DWORD va, ubi;
    const char* hex;
    const char* ubiHex;
    const char* what;
};
const Sig kSigs[] = {
    {0x0055D637, 0x0055DD03, "6A 00 FF 74 24 18 8B F1 FF 74 24 18 53 E8 7F FD FF FF", nullptr, "equip body (-> 0x55D3C8)"},
    {0x005427DD, 0x00542F04, "8B 08 8D 51 01 89 10 8A 46 44 33 DB 3C 02 89 8E 18 0E 00 00", nullptr,
     "weapon serial at begin-play"},
    {0x0053EC45, 0x0053F374, "55 8B EC 8B 45 08 83 EC 0C 53 8B D9 8B 8B 94 0D", nullptr, "spawn upgrade at index"},
    {0x0053ECC8, 0x0053F3F7, "8B CB E8 ?? ?? ?? ?? EB 02 33 C0", nullptr, "spawn upgrade: attach call"},
    {0x0053EC0A, 0x0053F339, "56 8B 74 24 08 57 56 8B F9 E8 5A EA FF FF 83 F8 FF", nullptr, "attach upgrade"},
    {0x0053E5CA, 0x0053ECF9, "8B 43 7C 85 78 68 ?? ?? ?? ?? ?? ?? E8 0A F4 FF FF", nullptr, "NPC shooter test"},
    {0x0053E697, 0x0053EDC6, "FF 75 0C 05 94 00 00 00 50 E8 BA F2 EE FF", "FF 75 0C 05 94 00 00 00 50 E8 74 F4 EE FF",
     "NPC damage table path"},
    // Ubisoft: a near copy follows at 0x84535C (returns another field type): checked through its call.
    {0x00845154, 0x00845338, "8B 41 28 85 C0 74 18 8B 40 5C 8B 4C 24 04",
     "8B 41 28 85 C0 74 18 8B 40 5C 8B 4C 24 04 8D 04 88 83 38 00 74 09 8B 08 E8 70 02 09 00", "Session::GetInt"},
    {0x004ED6C8, 0x004EDAA7, "83 3D 40 EC 41 01 00 75 37", "83 3D 00 FD 41 01 00 75 37", "map list singleton"},
    {0x008554CB, 0x00855770, "55 8B EC 51 53 56 8B F1 57 8B 7E 08", nullptr, "map list find by id"},
};

// The running build's address and bytes of a signature.
DWORD SigVA(const Sig& s) { return scc::VA(s.va, s.ubi); }
const char* SigHex(const Sig& s) {
    return scc::GameBuild() == scc::BUILD_UBI2015 && s.ubiHex ? s.ubiHex : s.hex;
}

// ---------------------------------------------------------------------------------------------
// Attachment kinds, by the upgrade type byte (+0x7DC) of an upgrade object or a class's default
// object (class +0x1C0), as the bench reads it. Types from a live scan: 1 reflex / pistol reflex,
// 2 extended magazine, 4 suppressor, 5 stock, 6 scope 2x, 7 scope 4x, 8 hollow point, 9 match
// grade; 3 (laser) by elimination.
// ---------------------------------------------------------------------------------------------
enum Kind { kLaser, kAmmo, kMagazine, kReflex, kStock, kScope, kSuppressor, kKinds };
struct KindDef {
    const char* key;   // name in [Upgrades] Order
    BYTE type[2];      // upgrade type bytes (0 = unused)
    const char* name[2];
};
const KindDef kKindDefs[kKinds] = {
    {"Laser", {3, 0}, {"LaserSight", nullptr}},
    {"Ammo", {8, 9}, {"HollowPointAmmo", "MatchGradeAmmo"}},
    {"Magazine", {2, 0}, {"ExtendedMagazine", nullptr}},
    {"Reflex", {1, 0}, {"ReflexSight", nullptr}},
    {"Stock", {5, 0}, {"GunStock", nullptr}},
    {"Scope", {6, 7}, {"Scope2X", "Scope4X"}},
    {"Suppressor", {4, 0}, {"Suppressor", nullptr}},
};
constexpr DWORD UP_Type = 0x7DC;

// ---------------------------------------------------------------------------------------------
// Config / log
// ---------------------------------------------------------------------------------------------
struct Config {
    bool enabled = true;
    float first = 0.0f, last = 4.0f, other = 2.0f;
    int lateBonus = 1;
    float lateAfter = 90.0f;
    int order[kKinds] = {};
    int orderCount = 0;
    bool playerDamage = true;
    bool coop = false;
    bool log = true;
};
Config g_cfg;
char g_dir[MAX_PATH];
FILETIME g_iniTime = {};
DWORD g_lastIniCheck = 0;

float Clamp(float v, float lo, float hi) { return v < lo ? lo : v > hi ? hi : v; }

void ParseOrder(const char* s) {
    g_cfg.orderCount = 0;
    char buf[256];
    strncpy_s(buf, s, _TRUNCATE);
    char* ctx = nullptr;
    for (char* t = strtok_s(buf, " ,;\t", &ctx); t; t = strtok_s(nullptr, " ,;\t", &ctx)) {
        for (int k = 0; k < kKinds; ++k) {
            if (_stricmp(t, kKindDefs[k].key) != 0) continue;
            bool dup = false;
            for (int i = 0; i < g_cfg.orderCount; ++i) dup |= g_cfg.order[i] == k;
            if (!dup) g_cfg.order[g_cfg.orderCount++] = k;
        }
    }
}

void LoadConfig() {
    g_cfg.enabled = GetPrivateProfileIntA("Upgrades", "Enabled", 1, g_ini) != 0;
    g_cfg.first = Clamp(ReadFloat("Upgrades", "FirstMission", 0.0f), 0.0f, 3.0f);
    g_cfg.last = Clamp(ReadFloat("Upgrades", "LastMission", 4.0f), 0.0f, 3.0f);
    g_cfg.other = Clamp(ReadFloat("Upgrades", "OtherMaps", 2.0f), 0.0f, 3.0f);
    g_cfg.lateBonus = static_cast<int>(GetPrivateProfileIntA("Upgrades", "LateBonus", 1, g_ini));
    if (g_cfg.lateBonus < 0 || g_cfg.lateBonus > 3) g_cfg.lateBonus = g_cfg.lateBonus < 0 ? 0 : 3;
    g_cfg.lateAfter = Clamp(ReadFloat("Upgrades", "LateAfter", 90.0f), 0.0f, 3600.0f);
    char order[256];
    GetPrivateProfileStringA("Upgrades", "Order", "Laser Magazine Reflex Ammo Stock Scope Suppressor", order,
                             sizeof(order), g_ini);
    ParseOrder(order);
    g_cfg.playerDamage = GetPrivateProfileIntA("Upgrades", "PlayerDamage", 1, g_ini) != 0;
    g_cfg.coop = GetPrivateProfileIntA("Upgrades", "Coop", 0, g_ini) != 0;
    g_cfg.log = GetPrivateProfileIntA("Upgrades", "Log", 1, g_ini) != 0;
}

void LogConfig(const char* what) {
    char order[128] = "";
    for (int i = 0; i < g_cfg.orderCount; ++i) {
        if (i) strcat_s(order, " ");
        strcat_s(order, kKindDefs[g_cfg.order[i]].key);
    }
    Log("%s: Enabled=%d First=%.2f Last=%.2f Other=%.2f LateBonus=%d LateAfter=%.0f PlayerDamage=%d Coop=%d Order=%s",
        what, g_cfg.enabled, g_cfg.first, g_cfg.last, g_cfg.other, g_cfg.lateBonus, g_cfg.lateAfter,
        g_cfg.playerDamage, g_cfg.coop, order);
}

bool Networked() {
    __try {
        return *reinterpret_cast<volatile DWORD*>(G_NetSession) != 0;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return false;
    }
}

void MaybeReloadConfig() {
    // In a networked session only Conviction.Sync may change settings (both PCs at the same time).
    if (Networked()) return;
    DWORD now = GetTickCount();
    if (now - g_lastIniCheck < 1000) return;
    g_lastIniCheck = now;
    FILETIME t;
    if (!IniTime(&t) || CompareFileTime(&t, &g_iniTime) == 0) return;
    g_iniTime = t;
    LoadConfig();
    LogConfig("INI reloaded");
}

// Mod rules in force right now.
bool Active() {
    MaybeReloadConfig();
    if (!g_cfg.enabled) return false;
    if (Networked() && !g_cfg.coop) return false;
    return true;
}

inline int& I32(BYTE* p, DWORD off) { return *reinterpret_cast<int*>(p + off); }
inline DWORD& U32(BYTE* p, DWORD off) { return *reinterpret_cast<DWORD*>(p + off); }
inline BYTE* PTR(BYTE* p, DWORD off) { return reinterpret_cast<BYTE*>(U32(p, off)); }

// Class name of a polymorphic object from its MSVC RTTI ("ALaserSight@@..."), or "?".
const char* ClassName(BYTE* obj) {
    __try {
        if (!obj) return "null";
        DWORD vt = U32(obj, 0);
        if (vt < 0x00F00000 || vt >= 0x01400000) return "?";
        BYTE* col = reinterpret_cast<BYTE*>(*reinterpret_cast<DWORD*>(vt - 4));
        DWORD c = reinterpret_cast<DWORD>(col);
        if (c < 0x00F00000 || c >= 0x01400000) return "?";
        BYTE* td = PTR(col, 0xC);
        DWORD t = reinterpret_cast<DWORD>(td);
        if (t < 0x00F00000 || t >= 0x01600000) return "?";
        const char* n = reinterpret_cast<const char*>(td + 8);
        if (n[0] != '.' || n[1] != '?' || n[2] != 'A') return "?";
        return n + 4;  // skip ".?AV"
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return "?";
    }
}

// "AGI_Gun_SMG_MP5@@" -> "AGI_Gun_SMG_MP5" (for the log).
void ShortName(BYTE* obj, char* out, size_t n) {
    strncpy_s(out, n, ClassName(obj), _TRUNCATE);
    if (char* at = strstr(out, "@@")) *at = 0;
}

// Kind of an upgrade object (or default object); *name gets its upgrade's name.
int KindOf(BYTE* obj, const char** name = nullptr) {
    if (!obj) return -1;
    BYTE t = 0;
    __try {
        t = obj[UP_Type];
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return -1;
    }
    for (int k = 0; k < kKinds; ++k)
        for (int j = 0; j < 2; ++j)
            if (t && kKindDefs[k].type[j] == t) {
                if (name) *name = kKindDefs[k].name[j];
                return k;
            }
    return -1;
}

// A guard: an AI pawn that is not a player.
bool IsGuard(BYTE* p) {
    __try {
        return p && (U32(p, A_Flags64) & 0x100000) == 0 && (U32(p, A_Flags68) & 0x14000) != 0;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return false;
    }
}

int AttachedCount(BYTE* w) {
    __try {
        int n = I32(w, W_UpgradeCount);
        if (n <= 0 || n > 64) return 0;
        DWORD* arr = reinterpret_cast<DWORD*>(PTR(w, W_Upgrades));
        if (!arr) return 0;
        int c = 0;
        for (int i = 0; i < n; ++i)
            if (arr[i]) ++c;
        return c;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return 0;
    }
}

bool HasKind(BYTE* w, int kind) {
    __try {
        int n = I32(w, W_UpgradeCount);
        if (n <= 0 || n > 64) return false;
        DWORD* arr = reinterpret_cast<DWORD*>(PTR(w, W_Upgrades));
        if (!arr) return false;
        for (int i = 0; i < n; ++i)
            if (arr[i] && KindOf(reinterpret_cast<BYTE*>(arr[i])) == kind) return true;
        return false;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return false;
    }
}

using SpawnUpgradeFn = int(__fastcall*)(BYTE* w, void*, int index);
using AttachFn = int(__fastcall*)(BYTE* w, void*, BYTE* upgrade);
const DWORD FN_Attach = scc::VA(0x0053EC0A, 0x0053F339);
const DWORD CALL_Attach = scc::VA(0x0053ECCA, 0x0053F3F9);       // in 0x53EC45: E8 -> 0x53EC0A(spawned actor)

// 0x53EC45 passes SpawnActor's result straight to the attach, which reads it (+0x24) unchecked: a
// failed spawn would crash. Retail never checks; this guards the player's path as well.
DWORD g_nextAttach = FN_Attach;  // the original, or another module's hook already on the call
int __fastcall Hook_Attach(BYTE* w, void*, BYTE* upgrade) {
    if (!upgrade) {
        Log("attachment spawn failed on %p: skipped", w);
        return 0;
    }
    return reinterpret_cast<AttachFn>(g_nextAttach)(w, nullptr, upgrade);
}
const SpawnUpgradeFn SpawnUpgrade = reinterpret_cast<SpawnUpgradeFn>(FN_SpawnUpgrade);

// ---------------------------------------------------------------------------------------------
// Map name (session first; outside networked sessions the last UMDS\<map>.umd opened)
// ---------------------------------------------------------------------------------------------
bool g_sessionOk = false;
CRITICAL_SECTION g_mapLock;
char g_fileMap[64] = "";
char g_lastMap[64] = "";

bool StartsWithI(const char* s, const char* prefix) { return _strnicmp(s, prefix, strlen(prefix)) == 0; }

// "..\Maps\Sparse.C01_MafiaClub.umd?opts" -> "C01_MafiaClub"
void NormalizeMapName(const char* in, char* out, size_t n) {
    const char* b = in;
    for (const char* p = in; *p; ++p)
        if (*p == '\\' || *p == '/') b = p + 1;
    if (StartsWithI(b, "Sparse.")) b += 7;
    strncpy_s(out, n, b, _TRUNCATE);
    if (char* q = strchr(out, '?')) *q = 0;
    if (char* dot = strrchr(out, '.')) *dot = 0;
}

using SessionGetIntFn = int(__fastcall*)(void* self, void*, int idx);
using MapListFn = BYTE*(__cdecl*)();
using MapListFindFn = BYTE*(__fastcall*)(void* self, void*, int id);

bool SessionMap(char* out, size_t n) {
    out[0] = 0;
    if (!g_sessionOk) return false;
    __try {
        void* sess = *reinterpret_cast<void**>(VA_Session);
        if (!sess) return false;
        int id = reinterpret_cast<SessionGetIntFn>(FN_SessionGetInt)(sess, nullptr, 0);
        BYTE* list = reinterpret_cast<MapListFn>(FN_MapList)();
        if (!list) return false;
        BYTE* e = reinterpret_cast<MapListFindFn>(FN_MapListFind)(list, nullptr, id);
        if (!e) return false;
        const char* s = *reinterpret_cast<const char**>(e + MAP_Name);
        int len = *reinterpret_cast<int*>(e + MAP_Name + 4);
        if (!s || len <= 1 || len > 260) return false;
        char raw[MAX_PATH];
        size_t i = 0;
        for (; i + 1 < sizeof(raw) && i < static_cast<size_t>(len) && s[i]; ++i) raw[i] = s[i];
        raw[i] = 0;
        NormalizeMapName(raw, out, n);
        return out[0] != 0;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        out[0] = 0;
        return false;
    }
}

// Session game mode (idx 3): 0 story, 1 Hunter, 2 co-op story, 3 Last Stand, 4 Face-Off,
// 5 Infiltration; -1 without a session.
int GameMode() {
    if (!g_sessionOk) return -1;
    __try {
        void* sess = *reinterpret_cast<void**>(VA_Session);
        return sess ? reinterpret_cast<SessionGetIntFn>(FN_SessionGetInt)(sess, nullptr, 3) : -1;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return -1;
    }
}

void GetMap(char* out, size_t n) {
    const char* src = "session";
    if (!SessionMap(out, n)) {
        // The file fallback is this PC's own load history: never used in a networked session.
        out[0] = 0;
        if (Networked()) return;
        src = "file";
        EnterCriticalSection(&g_mapLock);
        strncpy_s(out, n, g_fileMap, _TRUNCATE);
        LeaveCriticalSection(&g_mapLock);
    }
    if (out[0] && _stricmp(out, g_lastMap) != 0) {
        strncpy_s(g_lastMap, out, _TRUNCATE);
        Log("Map: %s (from %s, mode %d)", out, src, GameMode());
    }
}

void OnFileOpened(const char* path) {
    const char* slash = strrchr(path, '\\');
    const char* slash2 = strrchr(path, '/');
    if (slash2 > slash) slash = slash2;
    if (!slash) return;
    const char* name = slash + 1;
    size_t len = strlen(name);
    if (len < 5 || _stricmp(name + len - 4, ".umd") != 0) return;
    {
        char dir[MAX_PATH];
        size_t dl = static_cast<size_t>(slash - path);
        if (dl >= sizeof(dir)) return;
        memcpy(dir, path, dl);
        dir[dl] = 0;
        const char* d = strrchr(dir, '\\');
        const char* d2 = strrchr(dir, '/');
        if (d2 > d) d = d2;
        if (_stricmp(d ? d + 1 : dir, "UMDS") != 0) return;
    }
    char base[64];
    size_t bl = len - 4;
    if (bl >= sizeof(base)) return;
    memcpy(base, name, bl);
    base[bl] = 0;
    const char* b = base;
    if (StartsWithI(b, "Sparse.")) b += 7;
    if (_stricmp(b, "Sparse") == 0 || _stricmp(b, "Conviction") == 0 || StartsWithI(b, "PEC-") ||
        StartsWithI(b, "loc-") || _stricmp(b, "dynamicxbox") == 0)
        return;
    EnterCriticalSection(&g_mapLock);
    strcpy_s(g_fileMap, b);
    LeaveCriticalSection(&g_mapLock);
}

using CreateFileA_t = HANDLE(WINAPI*)(LPCSTR, DWORD, DWORD, LPSECURITY_ATTRIBUTES, DWORD, DWORD, HANDLE);
using CreateFileW_t = HANDLE(WINAPI*)(LPCWSTR, DWORD, DWORD, LPSECURITY_ATTRIBUTES, DWORD, DWORD, HANDLE);
CreateFileA_t g_origCreateFileA = nullptr;
CreateFileW_t g_origCreateFileW = nullptr;

HANDLE WINAPI Hook_CreateFileA(LPCSTR fn, DWORD acc, DWORD share, LPSECURITY_ATTRIBUTES sa, DWORD disp, DWORD flags,
                               HANDLE tmpl) {
    HANDLE h = g_origCreateFileA(fn, acc, share, sa, disp, flags, tmpl);
    if (h != INVALID_HANDLE_VALUE && fn) {
        __try {
            OnFileOpened(fn);
        } __except (EXCEPTION_EXECUTE_HANDLER) {
        }
    }
    return h;
}

HANDLE WINAPI Hook_CreateFileW(LPCWSTR fn, DWORD acc, DWORD share, LPSECURITY_ATTRIBUTES sa, DWORD disp, DWORD flags,
                               HANDLE tmpl) {
    HANDLE h = g_origCreateFileW(fn, acc, share, sa, disp, flags, tmpl);
    if (h != INVALID_HANDLE_VALUE && fn) {
        __try {
            char a[MAX_PATH * 2];
            if (WideCharToMultiByte(CP_ACP, 0, fn, -1, a, sizeof(a), nullptr, nullptr) > 0) OnFileOpened(a);
        } __except (EXCEPTION_EXECUTE_HANDLER) {
        }
    }
    return h;
}

int PatchIAT(HMODULE mod) {
    auto base = reinterpret_cast<BYTE*>(mod);
    auto dos = reinterpret_cast<IMAGE_DOS_HEADER*>(base);
    if (dos->e_magic != IMAGE_DOS_SIGNATURE) return 0;
    auto nt = reinterpret_cast<IMAGE_NT_HEADERS*>(base + dos->e_lfanew);
    auto& dirEnt = nt->OptionalHeader.DataDirectory[IMAGE_DIRECTORY_ENTRY_IMPORT];
    if (!dirEnt.VirtualAddress) return 0;
    int patched = 0;
    for (auto imp = reinterpret_cast<IMAGE_IMPORT_DESCRIPTOR*>(base + dirEnt.VirtualAddress); imp->Name; ++imp) {
        const char* dll = reinterpret_cast<const char*>(base + imp->Name);
        if (_stricmp(dll, "kernel32.dll") != 0 && _stricmp(dll, "kernelbase.dll") != 0) continue;
        if (!imp->OriginalFirstThunk) continue;
        auto names = reinterpret_cast<IMAGE_THUNK_DATA*>(base + imp->OriginalFirstThunk);
        auto funcs = reinterpret_cast<IMAGE_THUNK_DATA*>(base + imp->FirstThunk);
        for (; names->u1.AddressOfData; ++names, ++funcs) {
            if (IMAGE_SNAP_BY_ORDINAL(names->u1.Ordinal)) continue;
            auto ibn = reinterpret_cast<IMAGE_IMPORT_BY_NAME*>(base + names->u1.AddressOfData);
            void* repl = nullptr;
            if (strcmp(reinterpret_cast<char*>(ibn->Name), "CreateFileA") == 0) {
                if (!g_origCreateFileA) g_origCreateFileA = reinterpret_cast<CreateFileA_t>(funcs->u1.Function);
                repl = reinterpret_cast<void*>(&Hook_CreateFileA);
            } else if (strcmp(reinterpret_cast<char*>(ibn->Name), "CreateFileW") == 0) {
                if (!g_origCreateFileW) g_origCreateFileW = reinterpret_cast<CreateFileW_t>(funcs->u1.Function);
                repl = reinterpret_cast<void*>(&Hook_CreateFileW);
            }
            if (!repl || reinterpret_cast<void*>(funcs->u1.Function) == repl) continue;
            DWORD old;
            if (VirtualProtect(&funcs->u1.Function, sizeof(void*), PAGE_READWRITE, &old)) {
                funcs->u1.Function = reinterpret_cast<ULONG_PTR>(repl);
                VirtualProtect(&funcs->u1.Function, sizeof(void*), old, &old);
                ++patched;
            }
        }
    }
    return patched;
}

void InstallFileHooks() {
    // Chain to whatever the import tables already hold (another plugin's hook), not straight to kernel32.
    scc::PatchLock lock;
    const char* mods[] = {nullptr, "Lead3DEngine.dll", "Lead3DOffline.dll", "LeadD3DRender.dll", "LeadD3DRenderR.dll"};
    for (const char* m : mods)
        if (HMODULE h = m ? GetModuleHandleA(m) : GetModuleHandleA(nullptr)) PatchIAT(h);
    HMODULE k32 = GetModuleHandleA("kernel32.dll");
    if (!g_origCreateFileA) g_origCreateFileA = reinterpret_cast<CreateFileA_t>(GetProcAddress(k32, "CreateFileA"));
    if (!g_origCreateFileW) g_origCreateFileW = reinterpret_cast<CreateFileW_t>(GetProcAddress(k32, "CreateFileW"));
}

// ---------------------------------------------------------------------------------------------
// Progression
// ---------------------------------------------------------------------------------------------
// Campaign progress of a map, 0..1, or -1 for maps outside the two campaigns.
float MapProgress(const char* m) {
    auto digits = [](const char* s) { return s[0] >= '0' && s[0] <= '9' && s[1] >= '0' && s[1] <= '9' && s[2] == '_'; };
    if (digits(m)) {  // story 01..11
        int n = (m[0] - '0') * 10 + (m[1] - '0');
        if (n >= 1 && n <= 11) return (n - 1) / 10.0f;
    }
    if ((m[0] == 'C' || m[0] == 'c') && digits(m + 1)) {  // co-op story C01..C05
        int n = (m[1] - '0') * 10 + (m[2] - '0');
        if (n >= 1 && n <= 5) return (n - 1) / 4.0f;
    }
    return -1.0f;
}

DWORD Mix(DWORD h) {
    h ^= h >> 16;
    h *= 0x7FEB352Du;
    h ^= h >> 15;
    h *= 0x846CA68Bu;
    h ^= h >> 16;
    return h;
}

DWORD HashStr(const char* s) {
    DWORD h = 2166136261u;
    for (; *s; ++s) h = (h ^ static_cast<BYTE>(*s | 0x20)) * 16777619u;
    return h;
}

// Guard guns already handled this level, by the serial the game gives every gun at begin-play
// (weapon +0xE18, from a counter in the game info: the same on both co-op PCs). Equip runs again on
// draws and swaps; a handled gun is never rolled again. Serials restart every map (the counter is
// [LevelInfo+0x7FC]+0x418, 0x5427CD), so a map load (scc::LevelGen), another LevelInfo or level time
// going back (checkpoint load) empties the list, on both co-op PCs at the same equip.
constexpr int kMaxDone = 1024;
DWORD g_done[kMaxDone] = {};
int g_doneCount = 0, g_doneNext = 0;
scc::LevelWatch g_doneLevel;

bool Handled(DWORD serial) {
    for (int i = 0; i < g_doneCount; ++i)
        if (g_done[i] == serial) return true;
    return false;
}

void MarkHandled(DWORD serial) {
    g_done[g_doneNext] = serial;
    g_doneNext = (g_doneNext + 1) % kMaxDone;
    if (g_doneCount < kMaxDone) ++g_doneCount;
}

bool LevelTime(BYTE* pawn, BYTE** level, float* now) {
    __try {
        BYTE* li = pawn ? PTR(pawn, A_Level) : nullptr;
        if (!li) return false;
        *level = li;
        *now = *reinterpret_cast<float*>(li + LI_TimeSeconds);
        return true;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return false;
    }
}

void UpgradeGuardGun(BYTE* w, BYTE* guard) {
    float now = 0.0f;
    BYTE* li = nullptr;
    if (!LevelTime(guard, &li, &now)) return;
    if (g_doneLevel.Changed(li, now)) g_doneCount = g_doneNext = 0;
    DWORD serial = 0;
    __try {
        serial = U32(w, W_Serial);
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return;
    }
    if (!serial || Handled(serial)) return;  // 0: the gun never ran begin-play (no slots either)
    MarkHandled(serial);

    char map[64];
    GetMap(map, sizeof(map));
    int mode = GameMode();
    // The C01..C05 maps also host Deniable Ops: only the story modes ramp.
    float p = mode == 0 || mode == 2 || mode == -1 ? MapProgress(map) : -1.0f;
    float target = p < 0.0f ? g_cfg.other : g_cfg.first + (g_cfg.last - g_cfg.first) * p;
    int t100 = static_cast<int>(lroundf(target * 100.0f));
    bool late = g_cfg.lateBonus > 0 && now >= g_cfg.lateAfter;
    if (late) t100 += g_cfg.lateBonus * 100;
    DWORD roll = Mix(HashStr(map) ^ (serial * 0x9E3779B9u)) % 100;
    int want = t100 / 100 + (static_cast<int>(roll) < t100 % 100 ? 1 : 0);
    if (want <= 0) {
        if (g_cfg.log) Log("guard gun #%lu (t=%.0f): none this time", serial, now);
        return;
    }

    char added[160] = "";
    int got = 0, cap = 0;
    const char* skip = nullptr;
    __try {
        // 0x53EC45 indexes the slot array (+0xDA0, +0xDA4 slots) by the supported-list index without a
        // bounds check, and 0x53EC0A finds the slot by class over +0xDA4. Only call it when both lists
        // line up and the slot is empty: then the attach can't miss a slot and leave a stray actor.
        int n = I32(w, W_SupportedCount);
        BYTE* sup = PTR(w, W_Supported);
        DWORD* slots = reinterpret_cast<DWORD*>(PTR(w, W_Upgrades));
        if (n <= 0 || n > 64 || !sup) skip = "no supported list";
        else if (I32(w, W_UpgradeCount) != n || !slots) skip = "slots not ready";
        cap = skip ? 0 : n - AttachedCount(w);
        if (want > cap) want = cap;  // a gun takes one of each supported attachment, no more
        for (int o = 0; o < g_cfg.orderCount && got < want; ++o) {
            int kind = g_cfg.order[o];
            if (HasKind(w, kind)) continue;  // one per kind: never two sights or two ammo types
            for (int i = 0; i < n; ++i) {
                BYTE* cls = PTR(sup, 4 * i);
                const char* nm = "?";
                if (!cls || slots[i] || KindOf(PTR(cls, CLS_Default), &nm) != kind) continue;
                if (!SpawnUpgrade(w, nullptr, i) || !slots[i]) continue;
                ++got;
                if (added[0]) strcat_s(added, ", ");
                strcat_s(added, nm);
                break;
            }
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        Log("exception while upgrading a guard's gun %p", w);
        return;
    }
    if (g_cfg.log) {
        char gun[64];
        ShortName(w, gun, sizeof(gun));
        Log("guard gun #%lu %s (t=%.0f%s): %d of %d (gun takes %d) -> %s", serial, gun, now, late ? ", late" : "",
            got, want, cap, skip ? skip : got ? added : "none in Order");
    }
}

// ---------------------------------------------------------------------------------------------
// Hooks
// ---------------------------------------------------------------------------------------------
// A guard's own gun: an AGI_Gun_* (not a turret or a security device's weapon) whose owner is a guard.
bool IsGuardGun(BYTE* w) {
    return strncmp(ClassName(w), "AGI_Gun_", 8) == 0 && IsGuard(PTR(w, W_Owner));
}

using EquipFn = int(__fastcall*)(BYTE* pawn, void*, BYTE* item, int attach, int bone);
EquipFn g_origEquip = nullptr;
BYTE g_tramp[16];

// AEPawn equip (0x55D631, thiscall(item, attach, bone), ret 0xC): sets the item's owner, attaches it
// and makes a weapon the pawn's current one (+0x664). Guards get their guns here, never via GiveTo.
int __fastcall Hook_Equip(BYTE* pawn, void*, BYTE* item, int attach, int bone) {
    int r = g_origEquip(pawn, nullptr, item, attach, bone);
    __try {
        if (item && IsGuard(pawn) && PTR(item, W_Owner) == pawn && IsGuardGun(item) && Active())
            UpgradeGuardGun(item, pawn);
    } __except (EXCEPTION_EXECUTE_HANDLER) {
    }
    return r;
}

// Does this AI-shot bullet use the player's damage formula?
bool __cdecl UsePlayerDamage(BYTE* w) {
    if (!g_cfg.playerDamage || !Active()) return false;
    __try {
        return IsGuardGun(w);
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return false;
    }
}

// Replaces "jne 0x53E697" at 0x53E5D0 (flags from "test [owner+0x68], 0x14000").
__declspec(naked) void Stub_DamagePath() {
    __asm {
        jz player           // not an AI shooter: retail player path
        pushad
        push ebx            // the weapon
        call UsePlayerDamage
        add esp, 4
        test al, al
        popad               // leaves the flags alone
        jnz player
        push g_npcDamage    // NPC table (0x53E697)
        ret
    player:
        push g_playerDamage // player formula (0x53E5D6)
        ret
    }
}

// Points the call at `at` to `to`; whatever it called before goes into *next (chained, any load
// order). Caller holds PatchLock.
bool ChainCall5(DWORD at, void* to, DWORD* next) {
    if (*reinterpret_cast<BYTE*>(at) != 0xE8) return false;
    DWORD target = at + 5 + *reinterpret_cast<DWORD*>(at + 1);
    if (target == reinterpret_cast<DWORD>(to)) return true;
    *next = target;
    BYTE code[5] = {0xE8};
    *reinterpret_cast<DWORD*>(code + 1) = reinterpret_cast<DWORD>(to) - (at + 5);
    return scc::WriteCodeAtomic(at, code, 5);
}

// Equip entry: move the 6-byte prologue to a trampoline, or chain onto another module's jmp there.
// Caller holds PatchLock.
bool HookEquip() {
    BYTE* at = reinterpret_cast<BYTE*>(FN_Equip);
    BYTE jmp[6] = {0xE9, 0, 0, 0, 0, 0x90};
    *reinterpret_cast<DWORD*>(jmp + 1) = reinterpret_cast<DWORD>(&Hook_Equip) - (FN_Equip + 5);
    if (memcmp(at, kEquipPrologue, sizeof(kEquipPrologue)) == 0) {
        DWORD old;
        if (!VirtualProtect(g_tramp, sizeof(g_tramp), PAGE_EXECUTE_READWRITE, &old)) return false;
        memcpy(g_tramp, kEquipPrologue, sizeof(kEquipPrologue));
        g_tramp[6] = 0xE9;
        *reinterpret_cast<DWORD*>(g_tramp + 7) = FN_EquipBody - (reinterpret_cast<DWORD>(g_tramp) + 11);
        FlushInstructionCache(GetCurrentProcess(), g_tramp, sizeof(g_tramp));
        g_origEquip = reinterpret_cast<EquipFn>(reinterpret_cast<void*>(g_tramp));
        return scc::WriteCodeAtomic(FN_Equip, jmp, sizeof(jmp));
    }
    if (at[0] == 0xE9) {
        if (FN_Equip + 5 + *reinterpret_cast<DWORD*>(at + 1) == reinterpret_cast<DWORD>(&Hook_Equip)) return true;
        g_origEquip = reinterpret_cast<EquipFn>(FN_Equip + 5 + *reinterpret_cast<DWORD*>(at + 1));
        Log("Equip already hooked by another module: chaining to %p", g_origEquip);
        return scc::WriteCodeAtomic(FN_Equip, jmp, 5);
    }
    Log("Equip prologue does not match");
    return false;
}

bool Install() {
    if (scc::GameBuild() == scc::BUILD_UNKNOWN) {
        Log("Conviction_game.exe build not known (neither retail 1.04 nor Ubisoft Connect 2015)");
        return false;
    }
    bool ok = true;
    for (const Sig& s : kSigs)
        if (!CheckBytes(SigVA(s), SigHex(s))) {
            Log("Signature mismatch at %08lX (%s)", SigVA(s), s.what);
            if (SigVA(s) == FN_SessionGetInt || SigVA(s) == FN_MapList || SigVA(s) == FN_MapListFind) continue;
            ok = false;
        }
    g_sessionOk = true;
    for (const Sig& s : kSigs)
        if (SigVA(s) == FN_SessionGetInt || SigVA(s) == FN_MapList || SigVA(s) == FN_MapListFind)
            g_sessionOk &= CheckBytes(SigVA(s), SigHex(s));
    // The travel-URL builder reads g_pSession (retail 0x7C5C22).
    if (scc::GameBuild() == scc::BUILD_UBI2015)
        g_sessionOk &= CheckBytes(0x007C6100, "8B 0D 78 F0 42 01");
    else
        g_sessionOk &= CheckBytes(0x007C5C25, "8B 0D B8 DF 42 01");
    if (!ok) return false;
    scc::PatchLock lock;  // check and write each shared site in one go
    if (!ChainCall5(CALL_Attach, reinterpret_cast<void*>(&Hook_Attach), &g_nextAttach)) {
        Log("Attach call at %08lX is not a call: guards' guns left alone", CALL_Attach);
        return false;
    }
    if (g_nextAttach != FN_Attach) Log("Attach call already hooked by another module: chaining to %08lX", g_nextAttach);
    if (!HookEquip()) return false;
    if (!CheckBytes(JNE_NpcDamage, "0F 85 C1 00 00 00")) {
        Log("NPC damage test at %08lX changed by another module: PlayerDamage is off", JNE_NpcDamage);
        return true;
    }
    BYTE jmp[6] = {0xE9, 0, 0, 0, 0, 0x90};
    *reinterpret_cast<DWORD*>(jmp + 1) = reinterpret_cast<DWORD>(&Stub_DamagePath) - (JNE_NpcDamage + 5);
    if (!scc::WriteCodeAtomic(JNE_NpcDamage, jmp, sizeof(jmp))) Log("NPC damage path not patched: PlayerDamage is off");
    return true;
}

}  // namespace

BOOL APIENTRY DllMain(HMODULE module, DWORD reason, LPVOID) {
    if (reason != DLL_PROCESS_ATTACH) return TRUE;
    DisableThreadLibraryCalls(module);

    if (!IsGameProcess()) return TRUE;

    GetModuleFileNameA(module, g_dir, MAX_PATH);
    if (char* slash = strrchr(g_dir, '\\')) *slash = '\0';
    snprintf(g_ini, sizeof(g_ini), "%s\\ConvictionEnemyUpgrades.ini", g_dir);
    LoadConfig();
    IniTime(&g_iniTime);
    if (g_cfg.log) g_log = OpenLog(g_dir, "ConvictionEnemyUpgrades");
    LogConfig("ConvictionEnemyUpgrades 1 loaded");
    Log("Game build: %s", scc::BuildName(scc::GameBuild()));
    InitializeCriticalSection(&g_mapLock);
    if (!Install()) {
        Log("Unsupported game build; nothing was changed");
        return TRUE;
    }
    InstallFileHooks();
    if (!scc::InstallLevelGen()) Log("Map load counter not hooked; handled guns reset on LevelInfo or level time only");
    Log("Hooks installed (equip %08lX, damage path %08lX, map from session=%d)", FN_Equip, JNE_NpcDamage,
        g_sessionOk);
    return TRUE;
}

// Re-reads this mod's INI and applies every setting that can change while the game runs.
// Called by Conviction.Sync on the game thread, outside a running co-op match. Returns 1.
// Every setting is read at use time, so a reload is just LoadConfig.
extern "C" __declspec(dllexport) int __cdecl ConvictionReload() {
    if (!g_ini[0]) return 1;  // not loaded into the game
    LoadConfig();
    IniTime(&g_iniTime);
    LogConfig("Settings reloaded (Conviction.Sync)");
    return 1;
}
