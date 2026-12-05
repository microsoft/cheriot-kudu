// Copyright Microsoft Corporation
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// E2E_RV32 (Kudu with CHERIoTEn=0, spec_build VARIANT=rv32): the plain RV32
// spec has no capability types, but the harness keeps t_Capability as its
// register/PC value type so that one harness serves both builds. Under
// E2E_RV32 every value is a data capability (cheri.sv dataCap: address only,
// all other fields 0) on both the spec side (spec_api.sv) and the DUT side
// (cheri.sv regcap2sail and friends), so capability comparisons reduce to
// address comparisons. Layouts copied from the CHERIoT build (out/ibexspec.sv).
// Analysed in place of ext_bounds.sv, after the rv32 ibexspec.sv.

typedef struct {
    logic [8:0] B;
    logic [4:0] E;
    logic [8:0] T;
    bit access_system_regs;
    logic [31:0] address;
    bit zglobal;
    logic [3:0] otype;
    bit perm_user0;
    bit permit_execute;
    bit permit_load;
    bit permit_load_global;
    bit permit_load_mutable;
    bit permit_load_store_cap;
    bit permit_seal;
    bit permit_store;
    bit permit_store_local_cap;
    bit permit_unseal;
    logic [0:0] reserved;
    bit tag;
} t_Capability;

typedef struct {
    logic [8:0] B;
    logic [7:0] T;
    logic [31:0] address;
    logic [4:0] cE;
    logic [2:0] cotype;
    logic [5:0] cperms;
    logic [0:0] reserved;
} t_EncCapability;
