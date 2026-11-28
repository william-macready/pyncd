| Mutation | Cycle (broke, then restored build green) | File byte-identical | Expected failure seen | Result |
|---|---|---|---|---|
| GC1 (guard row may certify a read with own-context coefficient) | yes | yes | yes | PASS |
| GC2 (guard certificate ignores the guard bias) | yes | yes | yes | PASS |
| GC3 (or certifies through either side) | yes | yes | yes | PASS |
| GC4 (and needs both conjuncts) | yes | yes | yes | PASS |
| GC6 (mask local index taken as the iteration position) | yes | yes | yes | PASS |
| GC7 (mask adapter drops the leaf-width check) | yes | yes | yes | PASS |
| GC8 (Iverson guards certify unary reads) | yes | yes | yes | PASS |
| GC9 (mask adapter skips the single-consumer check) | yes | yes | yes | PASS |
| GC10 (sole-consumer check drops the block-output clause) | yes | yes | yes | PASS |
| GC11 (sole-consumer check drops the state-write clause) | yes | yes | yes | PASS |
| GC12 (compile Phase 5 ignores the step mask) | yes | yes | yes | PASS |
| GC13 (compile Phase 5 drops the Iverson guards) | yes | yes | yes | PASS |

12/12 cycles passed.
