// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <util.h>

extern int rv32_atest(void);

int mymain(void)
{
    prints("rv32_test_dcache: misaligned accesses straddling cached words\n");
    if (rv32_atest() == 0) {
        prints("rv32_test_dcache: dcache test passed\n");
    } else {
        prints("rv32_test_dcache: dcache test failed\n");
    }
    stop_sim();
    return 0;
}
