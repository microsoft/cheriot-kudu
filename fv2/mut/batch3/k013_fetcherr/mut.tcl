# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# k013_fetcherr: KUDU-013 reversed: fetch_fifo64 error flags lost (+ issuer mtval).
set act "$FF.in_err_i || (|$FF.err_q)"
if {$ierr} {
  # E2E_IERR=1 rerun (was ierr_20261129_180457/k013)
  set pre {\.(Cmt_Trap|Special_Post_Mtval|Special_State_Mtval|Special_Post_Mcause|Special_TrapExec|Fetch_Iss[01]|Spec_NoIntErr[01]|Inv_G_F[A-Za-z0-9]*)$}
} else {
  set pre {\.(Cmt_Trap|Special_Post_Mtval|Special_State_Mtval|Fetch_Iss[01])$}
}
