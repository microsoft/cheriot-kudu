// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

/* kudu-fv rv32 (Kudu with CHERIoTEn=0): definitions the kudu-fv sail-riscv
   model takes from cheriot-sail sources, which the rv32 build omits. */

/* Plain RV32I register file, x0-x31 (cheri_reg_type.sail: true, RV32E). */
let rv32e_register_file : bool = false

/* Used by findPendingInterrupt for the fast interrupts; as
   cheri_cap_common.sail (CHERIoT-Platform cheriot-sail, BSD-2-Clause). */
val count_trailing_zeros : forall 'N, 'N >=0 . bits('N) -> range(0, 'N)
function count_trailing_zeros(bv) = {
  foreach(i from 0 to ('N - 1) by 1 in inc) {
    if bv[i] == bitone then {
      return i;
    }
  };
  'N
}
