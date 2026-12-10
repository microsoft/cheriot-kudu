"""Hardware builds and coverage partitions for separate VCS coverage databases.

Functional coverage excludes bins per operating mode at run time (fcov_mode()
in sim/fcov/kudu_fcov_pkg.sv), so every mode has a different covergroup shape
and needs its own database:

  rv32  simv32 (CHERIoTEn=0)                    FCOV_RV32
  p0    simv   (CHERIoTEn=1) with +PMODE=0      FCOV_RV32
  p1    simv   (CHERIoTEn=1) with +PMODE=1      FCOV_CHERI
  p2    simv   (CHERIoTEn=1) with +PMODE=2      FCOV_SWITCH (pmode-switch tests)
"""

from pathlib import Path


BUILDS = {
    "cheriot": {"simv": "simv", "vdb": "simv.vdb"},
    "rv32": {"simv": "simv32", "vdb": "simv32.vdb"},
}

# Partition -> (hardware build, runtime +PMODE).  simv32 ignores +PMODE.
PARTITIONS = {
    "rv32": ("rv32", 0),
    "p0": ("cheriot", 0),
    "p1": ("cheriot", 1),
    "p2": ("cheriot", 2),
}

# Databases from the earlier per-build scheme (both pmodes merged together).
LEGACY_SUFFIXES = ("cheriot",)


def cov_partition(build, pmode):
    """The coverage partition of a simulation on one build at one +PMODE."""
    if build not in BUILDS:
        raise ValueError("hardware build must be cheriot or rv32")
    if build == "rv32":
        return "rv32"
    if pmode not in (0, 1, 2):
        raise ValueError("+PMODE must be 0, 1 or 2")
    return "p{}".format(pmode)


def partition_build(partition):
    return PARTITIONS[partition][0]


def build_cov_dir(base, partition):
    """<base>_<partition>.vdb, after removing an optional .vdb suffix."""
    if partition not in PARTITIONS:
        raise ValueError("coverage partition must be one of " + ", ".join(PARTITIONS))
    base = Path(base)
    name = base.name
    if name.endswith(".vdb"):
        name = name[:-4]
    return base.with_name("{}_{}.vdb".format(name, partition))
