// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
#include <util.h>
extern void *from_root(unsigned int);
extern void knobs_main(unsigned *buf, unsigned *res, volatile unsigned *tb);

static unsigned buf[64] __attribute__((aligned(64)));
static unsigned res[32] __attribute__((aligned(16)));
static int fails;

static void hex(unsigned v)
{
    const char *x = "0123456789abcdef";
    prints("0x");
    for (int i = 7; i >= 0; --i) send_char(x[(v >> (4 * i)) & 15]);
}

// Little-endian word at byte offset k of the initial pattern (byte k = k).
static unsigned wat(unsigned k)
{
    return k | (k + 1) << 8 | (k + 2) << 16 | (k + 3) << 24;
}

static void chk(const char *what, unsigned got, unsigned exp)
{
    if (got == exp) return;
    fails++;
    prints("KNOB MISMATCH "); prints((char *)what);
    prints(" got="); hex(got); prints(" exp="); hex(exp); prints("\n");
}

// Store of 0xa1b2c3d4 (n bytes) at byte offset off; neighbours untouched.
static void chk_st(const char *what, unsigned off, unsigned n)
{
    const unsigned char *b = (const unsigned char *)buf;
    unsigned v = 0xa1b2c3d4;
    for (unsigned i = 0; i < n; i++) chk(what, b[off + i], (v >> (8 * i)) & 0xff);
    chk(what, b[off - 1], off - 1);
    chk(what, b[off + n], off + n);
}

int mymain(int argc, int argv)
{
    (void)argc; (void)argv;
    fails = 0;               // .bss is not loaded by the memory model
    for (int i = 0; i < 64; i++) buf[i] = wat(4 * i);
    for (int i = 0; i < 32; i++) res[i] = 0;
    knobs_main(buf, res, (volatile unsigned *)from_root(0x83800000U));

    chk("cpuctrl", res[1], res[0]);
    chk("tsafe_off_tag", res[2], 1);
    chk("pdt_off_jal", res[3], 8);
    chk("alt_off_loop", res[4], 32);
    chk("ra_off_calls", res[5], 8);
    chk("dcache_off_ld", res[6], wat(8));
    chk("ua_lw1", res[7], wat(17));
    chk("ua_lw2", res[8], wat(18));
    chk("ua_lw3", res[9], wat(19));
    chk("ua_lh3", res[10], 0x1413);
    chk_st("ua_sw1", 33, 4);
    chk_st("ua_sw2", 42, 4);
    chk_st("ua_sw3", 51, 4);
    chk_st("ua_sh3", 59, 2);
    chk("sc_same_rc", res[11], 0);
    chk("sc_same_ld", res[12], 0x5a5a1234);
    chk("sc_next_rc", res[13], 0);
    chk("sc_next_ld", res[14], wat(100));
    chk("sc_mem", buf[24], 0x6b6b5678);
    chk("unal_ld1", res[15], wat(161));
    chk("unal_same", res[16], wat(160));
    chk("unal_ld2", res[17], wat(169));
    chk("unal_next", res[18], wat(172));
    chk("wfi_m_tw", res[19], 1);
    chk("wfi_u_cause", res[20], 2);
    chk("wfi_u_traps", res[21], 1);

    prints(fails ? "KNOB FAIL" : "KNOB PASS");
    prints(" fails="); send_char('0' + (fails > 9 ? 9 : fails));
    prints(" cpuctrl="); hex(res[0]);
    prints("\n");
    stop_sim();
    return fails != 0;
}
