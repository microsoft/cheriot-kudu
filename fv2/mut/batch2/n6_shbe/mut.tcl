# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# n6_shbe: SH at offset 2 uses byte enables 0011 (load_store_unit.sv). BMC escapee.
# step (was gateStep.sh; run only for BMC escapees)
set cfg(step,re) {\.(Mem_StoreBe|Mem_StoreData)$}
