| Mutation | Cycle (broke, then restored build green) | File byte-identical | Expected failure seen | Result |
|---|---|---|---|---|
| GC8 (Iverson guards certify unary reads) | yes | yes | yes | PASS |
| GC12 (compile Phase 5 ignores the step mask) | yes | yes | yes | PASS |
| GC13 (compile Phase 5 drops the Iverson guards) | yes | yes | yes | PASS |
| GC14 (Iverson guards ignore captured-state initialization) | yes | yes | yes | PASS |

4/4 cycles passed.
