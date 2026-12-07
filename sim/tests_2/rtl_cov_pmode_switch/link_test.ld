/* Copyright Microsoft Corporation
 * Licensed under the Apache License, Version 2.0, see LICENSE for details.
 * SPDX-License-Identifier: Apache-2.0
 */
/* Image starts at 0x80000000 (bin2vhx64 has no load address); boot PC 0x80000080. */
SECTIONS
{
  . = 0x80000000;
  .text :
  {
    *(.text.vec)
    . = 0x80000080;
    *(.text.init)
    *(.text .text.*)
    ASSERT(. <= 0x80003000, "code overlaps the data area");
  }
  mslot = 0x80003140;
}
