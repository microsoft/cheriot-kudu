# Copyright Microsoft Corporation
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#
# kudu-fv rv32 (VARIANT=rv32, Kudu with CHERIoTEn=0): the plain RV32 model
# of the cheriot-sail sail-riscv submodule, without any CHERIoT source.
# Order as in sail-riscv's Makefile; no F/D/V/N/Zfh/Zk*/VM sources.

SAIL_XLEN := riscv_xlen32.sail

RV32_PRELUDE = prelude.sail $(SAIL_XLEN) prelude_mem_metadata.sail prelude_mem.sail
RV32_REGS = riscv_reg_type.sail @RV32_DEFS@ riscv_regs.sail riscv_pc_access.sail riscv_sys_regs.sail \
	riscv_pmp_regs.sail riscv_pmp_control.sail riscv_ext_regs.sail \
	riscv_addr_checks_common.sail riscv_addr_checks.sail riscv_misa_ext.sail
RV32_SYS = riscv_csr_map.sail riscv_sys_exceptions.sail riscv_sync_exception.sail riscv_csr_ext.sail riscv_sys_control.sail
RV32_ARCH = $(RV32_PRELUDE) riscv_types_common.sail riscv_types_ext.sail riscv_types.sail riscv_vmem_types.sail \
	$(RV32_REGS) $(RV32_SYS) riscv_platform.sail riscv_mem.sail
RV32_INST = riscv_insts_begin.sail riscv_insts_base.sail riscv_insts_cext.sail riscv_insts_mext.sail \
	riscv_insts_zicsr.sail riscv_insts_hints.sail riscv_insts_zba.sail riscv_insts_zbb.sail \
	riscv_insts_zbc.sail riscv_insts_zbs.sail riscv_insts_zbkb.sail riscv_insts_zbkx.sail \
	riscv_insts_aext.sail riscv_jalr_seq.sail riscv_insts_end.sail riscv_decode_ext.sail

SAIL_SRCS = $(subst $(SAIL_RISCV_MODEL_DIR)/@RV32_DEFS@,$(abspath spec/rv32/rv32_defs.sail),\
	$(addprefix $(SAIL_RISCV_MODEL_DIR)/,$(RV32_ARCH) $(RV32_INST)))
