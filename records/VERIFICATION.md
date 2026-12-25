# Local verification evidence — 25 December 2026

The following are the completed local results for the three exact frozen signatures. The hash manifests in this release verify that the mathematical paper and frozen statement files are unchanged and the selected Lean release sources are byte-identical to those checked locally.

| Target | Proof modules / lines | Lean build | leanchecker | con-ron --verified | nanoda | Local comparator |
| --- | ---: | --- | --- | --- | --- | --- |
| Canard11.theorem_1_1 | 7 / 5,358 | PASS | PASS | 45,583 declarations accepted | PASS | PASS |
| Passage24.theorem_2_4 | 21 / 46,100 | PASS | PASS | 56,348 declarations accepted | PASS | PASS |
| Circuit32.theorem_3_2 | 4 / 4,787 | PASS | PASS | 34,761 declarations accepted | PASS | PASS |

Each theorem's axiom audit reports exactly `[propext, Classical.choice, Quot.sound]`. Solution and proof files contain no proof holes or imports of the respective Challenge. A Challenge specifies the frozen theorem using a placeholder; only the Solution proves it.

The local comparator reports that the Lean default kernel accepts the solution and that the solution is okay. These checks used pre-exported declarations and local no-sandbox comparator mode; the comparator itself warned that this mode is not a trusted protected-sandbox verification. The independent leanchecker, Con-Ron and Nanoda checks nevertheless passed. **Official Palomar protected preflight and registration are pending.** No Palomar acceptance is claimed for this paper at this stage.

The frozen mathematical statements and document inputs remain unchanged. GitHub CI independently builds each target, checks hashes, and audits axioms; see the live repository CI badge for its current status.
