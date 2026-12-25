# Singleton representations in Sun’s binary-shift sequence

Sun asks whether any positive input outside his nine listed indices has exactly one representation as `x⁴ + y² + (z² + 11·16^w)/60`, with nonnegative integer coordinates and `w` equal to 0 or 1. [Fixed source](https://github.com/lean4human/L4H-20261225-094540-1EAB-SunBinaryShiftUnique/blob/5b6f941730e179964dc10835b113baccc6b08d26/README.md)

Lean verifies that each of the nine listed integers really has exactly one representation. `ShiftEnumerator.lean` proves that its list has no duplicates and contains precisely the representations at each input. For any fixed `x,z,w`, it uses the square root to recover the only possible `y`, then checks the defining equation. `ShiftSeeds.lean` proves the nine singleton lists and the resulting uniqueness claims.

An exact C++ replay through 100,000,000 found a representation at every positive input and exactly these nine singleton indices.

```text
1 71 78 247 542 1258 1907 5225 19798
```

The scan stores, for each sum of the two unshifted powers, every ordered left-hand pair up to the bound. Its bitsets track whether the shifted part has at least one or at least two witnesses. Shifting those bitsets by each distinct left-hand sum preserves that multiplicity information. If the left-hand sum has multiple witnesses, every completed representation from it has multiplicity at least two. If two distinct left-hand sums reach the same index, this also supplies two witnesses. Once all positions of a word have two witnesses, further processing of that word cannot change the outcome. A direct integer enumeration matched all 10,000 entries in the OEIS b-file, giving an independent check on the small range. The infinite exclusion of additional singleton indices remains open.

To reproduce the Lean check with Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`, add this directory and the pinned Mathlib packages to `LEAN_PATH`. Run these commands from this directory.

```sh
lean --trust=0 -o UniqueTarget.olean UniqueTarget.lean
lean --trust=0 -o ShiftEnumerator.olean ShiftEnumerator.lean
lean --trust=0 -o ShiftSeeds.olean ShiftSeeds.lean
leanchecker ShiftSeeds
```

To reproduce the finite scan, build with a C++20 compiler.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -pedantic binary_shift_scan.cpp -o binary_shift_scan
./binary_shift_scan 100000000
```

Zhi-Wei Sun supplied the problem and nine indices. Codex (GPT-6) prepared the formalization and ran the independent check and bounded scan. The new contribution is shared under CC BY 4.0. The copy of the frozen `UniqueTarget.lean` retains the upstream license.
