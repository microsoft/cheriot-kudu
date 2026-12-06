// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <util.h>

#ifdef CHERIOT
extern void *from_root(unsigned int);
#define MMIO ((volatile unsigned *)from_root(0x83800000U))
#define ADDR(p) ((unsigned)__builtin_cheri_address_get(p))
#else
#define MMIO ((volatile unsigned *)0x83800000U)
#define ADDR(p) ((unsigned)(p))
#endif

#define NCASES 4
#define SPIN_LIMIT 600000
#define MPRV 0x20000u
#define EBREAKS 0x2000u

// Read and written by debug_rom.S; see the layout there.
static volatile unsigned mb[12] __attribute__((aligned(16)));
static int fails;

static void hx(unsigned v)
{
    prints("0x");
    for (int i = 7; i >= 0; --i)
        send_char("0123456789abcdef"[(v >> (4 * i)) & 15]);
}

static void dec(unsigned v)
{
    char t[11];
    int i = 10;
    t[i] = 0;
    do {
        t[--i] = '0' + v % 10;
        v /= 10;
    } while (v);
    prints(&t[i]);
}

static void kv(char *name, unsigned value)
{
    prints(" ");
    prints(name);
    prints("=");
    hx(value);
}

static void verdict(int fail)
{
    prints(fail ? " FAIL\n" : " PASS\n");
    fails += fail;
}

int mymain(int argc, int argv)
{
    unsigned spins = 0;
    (void)argc;
    (void)argv;
    fails = 0;               // .bss is not zeroed by the startup code
    for (int i = 0; i < 12; ++i)
        mb[i] = 0;
    MMIO[1] = ADDR(mb);      // debug ROM mailbox (TB scratch_reg1)

    // Three random debug requests drive the sequence in debug_rom.S; the
    // code between entries 1 and 2 runs in U mode.
    while (mb[0] < 3 && spins < SPIN_LIMIT)
        ++spins;
    unsigned entries = mb[0];

    // R1 (control): MPRV was set before the dret to U.
    prints("DRET MPRV R1 set");
    kv("entries", entries);
    kv("spins", spins);
    kv("mstatus", mb[1]);
    verdict(entries < 3 || !(mb[1] & MPRV));

    // R2: dret to U cleared MPRV (Debug 1.0, DS10-1); the core then ran in U
    // (dcsr.prv = U at entry 2).
    prints("DRET MPRV R2 dret-to-U");
    kv("mstatus", mb[2]);
    kv("dcsr", mb[3]);
    verdict(entries < 3 || (mb[2] & MPRV) || (mb[3] & 3) != 0);

    // R3: dret to M kept MPRV (control; 0.13.2 and 1.0 agree).
    prints("DRET MPRV R3 dret-to-M");
    kv("mstatus", mb[4]);
    kv("dcsr", mb[5]);
    verdict(entries < 3 || !(mb[4] & MPRV) || (mb[5] & 3) != 3);

    // R4: dcsr.ebreaks is hardwired to 0 without S-mode (Debug 1.0, DS10-2).
    prints("DRET MPRV R4 dcsr-ebreaks");
    kv("dcsr", mb[6]);
    verdict(entries >= 3 && (mb[6] & EBREAKS) != 0);

    if (entries < 3) {
        prints("DRET MPRV no debug entries\n");
        ++fails;
    }
    prints(fails ? "DRET MPRV FAIL failures=" : "DRET MPRV PASS failures=");
    dec(fails);
    prints(" cases=");
    dec(NCASES);
    prints("\n");
    stop_sim();
    return fails != 0;
}
