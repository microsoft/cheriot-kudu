# Scoreboard and commit

## Scoreboard

The scoreboard is an 8-entry dual-port FIFO that tracks in-flight
instructions until they commit. For every instruction it sends to an EX
pipeline, the issuer writes the pipeline ID and PC into the scoreboard, up
to two per cycle.

## Commit

The committer monitors the head of the scoreboard FIFO and the completion
status of the EX pipelines. Once the head instruction completes, it is popped
from the scoreboard and its register-file writeback is scheduled. This
ensures:

- precise exceptions,
- architectural ordering, and
- correct state updates.

## Register-file write ports

The Kudu register file has three write ports:

| Port | Used by |
|---|---|
| 0 | The older instruction committing this cycle, from ALU0, ALU1 or MULT |
| 1 | The younger instruction committing this cycle, from ALU0, ALU1 or MULT |
| 2 | The LS pipeline (dedicated, for write-data timing) |

Up to two instructions commit per cycle. If more than one port writes to the
same address in a cycle, the higher-numbered port takes precedence. The
committer holds back an LS write on port 2 if it would wrongly override a
younger write to the same register. The revocation check has a separate
tag-clear input to the register file.
