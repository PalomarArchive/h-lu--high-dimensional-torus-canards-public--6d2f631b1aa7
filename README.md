# Lean formalization of *When does a torus canard lie on an invariant torus?*

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-3b6ea5)](lean-toolchain)
[![Lean CI](https://github.com/h-lu/high-dimensional-torus-canards-public/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/high-dimensional-torus-canards-public/actions/workflows/lean.yml)
[![License](https://img.shields.io/badge/Lean%20code-Apache--2.0-blue)](LICENSE)

This Lean 4 development formalizes the three principal theorems in the signed 49-page paper by Haibo Lu ([PDF at the immutable manuscript commit](https://github.com/h-lu/high-dimensional-torus-canards-public/blob/76b4ffb2327733aaab45db40d58ee7265346c7fb/paper.pdf)). The frozen statements preserve the paper's assumptions and conclusions. Each theorem has its own Challenge (specification), Statement (definitions for the proof), Solution (verified theorem), and comparator configuration.

| Paper theorem | Mathematical content | Frozen statement | Complete proof |
| --- | --- | --- | --- |
| 1.1 | Two five-dimensional systems share the local canard passage, all parameter jets and shrinking tori; only one admits compact global containment. | [Challenge](Canard11/Challenge.lean) | [Solution](Canard11/Solution.lean) |
| 2.4 | Strong local torus-canard passage at a simple fold in arbitrary finite fast dimension, including transverse crossing, estimates and an embedded suspension. | [Challenge](Passage24/Challenge.lean) | [Solution](Passage24/Solution.lean) |
| 3.2 | Sufficient conditions for a global return graph and its compact invariant torus; quantitative certificate for a prescribed entrance point. | [Challenge](Circuit32/Challenge.lean) | [Solution](Circuit32/Solution.lean) |

All three solutions compile locally without `sorry`, `admit` or extra axioms; each target depends on only `propext`, `Classical.choice`, and `Quot.sound`. There are 32 proof modules and 56,245 proof-module lines (excluding frozen definitions, proof entry files and the reused libraries). The original development contains 93 Lean files and 100,733 lines, including the reusable library and specifications. See [verification evidence](records/VERIFICATION.md) for separate kernel checks and the important distinction between completed local verification and pending official Palomar verification.

## Reproduce

The toolchain and all Mathlib package revisions are pinned. From this directory:

```sh
lake exe cache get
lake build Challenge Solution
python3 check.py
```

Or check one theorem: `python3 check.py Passage24` (other keys are `Canard11` and `Circuit32`). The main manuscript repository branch provides the independent per-theorem CI. This code-only branch provides the unified official Palomar preflight and preserves the paper on the main branch under its existing license.

- [Paper correspondence (definitions, assumptions, conclusions)](CORRESPONDENCE.md)
- [Source provenance and license terms](SOURCES.md)
- [Frozen statement hashes](FROZEN-STATEMENTS.sha256)
- [Complete release source hashes](LEAN-SOURCES.sha256)

The unified [Challenge](Challenge.lean), [Solution](Solution.lean) and [Comparator configuration](comparator.json) cover all three theorems in one entry. The unified Challenge reproduces the original three frozen statement bodies, with imports combined, scopes explicitly closed, and explicit instance/proof-witness selection matching the standalone elaborations. The individual original Challenge files and solution modules are retained unchanged. The aggregate is 980 lines, 54,702 bytes. The original frozen Lakefile is saved as lakefile.baseline.toml; the only active Lakefile changes add the two aggregate build targets. The initial official preflight built the proof but rejected one merged-signature comparison. The corrected aggregate has an exact 409-declaration expression comparison and a successful local protected Comparator on pre-exported declarations; see [the repair record](records/UNIFIED-REPAIR.md). A new official protected-sandbox Palomar preflight and registration **are pending**.

The Lean code is distributed under the [Apache License 2.0](LICENSE). The manuscript remains CC BY 4.0. Reused source and third-party code retain their existing notices and licenses.
