# FHT-Zeros

Lean 4 work on one open point of the ladder theorem of the
[Floquet–Hadamard project](https://github.com/Sunseeker65/Floquet-Hadamard-Theorem): what happens at
the values of n where the prefactor C₅ (sixth powers of the masses) or C₇ (eighth powers) is zero.

**The aim.** C₅ and D₅ are never both zero, and C₇ and D₇ are never both zero (`AimFive`, `AimSeven`
in `FHTZeros/Definitions.lean`). Where the zeros lie, and how many there are, is not needed.
Both are proved: **`aim_five : AimFive`** in `FHTZeros/AimFive.lean` and **`aim_seven : AimSeven`** in
`FHTZeros/AimSeven.lean`.

| Module | Content |
| --- | --- |
| `Definitions.lean` | C₅, C₇, D₅, D₇ on the imaginary axis, and the two aims. |
| `Phases.lean` | `five_phases`: the integrand of C₅ is a sum of four cosines of multiples of πn with functions that are ≥ 0. |
| `Variation.lean` | `d_five_phases`: the integrand of D₅ is a sum of six cosines of multiples of πn with explicit functions. |
| `DFiveNumber.lean` | `d_five_number`: D₅ exists outside the collisions. `aim_five_iff`: `AimFive` as a statement about the numbers C₅ and D₅. |
| `LogConvex.lean` | `Geo`: products, sums and integrals of powers y^n are logarithmically convex in n. Values at a few points bound all n in between. |
| `Uniform.lean` | The numbers K₀, I₁, D of the chain have this property; bounds for K₀ for all n from 1/3 to 2/3. |
| `Finite.lean`, `Expand.lean` | The finite part: when it exists, why it is unique, and that `Audible` means it is not zero. |
| `FiveNumber.lean` | `five_number`, `five_audible`: C₅ exists outside the collisions, and `Audible` says exactly C₅ ≠ 0. |
| `AimFive.lean` | **`aim_five : AimFive`**. |
| `FiveRange.lean` | `cFive_zero`: C₅ can vanish only for n between 14175/30000 and 14191/30000 or between 15727/30000 and 15759/30000. |
| `FiveProgram.lean`, `DProgram.lean` | The programs that compute C₅ and D₅ for a whole interval of n, with an error bound. |
| `FiveChain.lean`, `FiveValue.lean`, `DChain.lean`, `DValue.lean`, `Quart.lean`, `Hats.lean` | The proof that these programs compute C₅ and D₅. |
| `FiveCells01.lean` to `FiveCells59.lean`, `DCell1.lean`, `DCell2.lean` | The intervals. The Lean kernel runs the programs (`decide +kernel`). The lists of numbers need no trust: the programs measure their errors. |
| `AimSeven.lean` | **`aim_seven : AimSeven`**. |
| `SevenRange.lean` | `cSeven_zero`: C₇ can vanish only for n in six intervals of length at most 8/42000, near 0.0976, 0.2945, 0.5284, 0.5459, 0.6994 and 0.8811. |
| `SevenNumber.lean`, `SevenDNumber.lean` | `seven_phases`, `d_seven_phases`: the integrands of C₇ and D₇ as sums of cosines of multiples of πn with explicit functions. |
| `SevenProgram.lean`, `SevenDProgram.lean` | The programs that compute C₇ and D₇ for a whole interval of n, with an error bound. |
| `SevenForm.lean`, `SevenChain.lean`, `SevenValue.lean`, `SevenDChain.lean`, `SevenDValue.lean` | The proof that these programs compute C₇ and D₇. |
| `SevenCell001.lean` to `SevenCell172.lean`, `DSevenCell1.lean` to `DSevenCell6.lean` | The intervals for C₇, and the six for D₇. |
| `Pack.lean` to `Value.lean` | Exact arithmetic with packed integers, series at t = 0, Chebyshev sums for large t, each with its error bound. |

The closed form of the chain comes from [FHT-Numerics](https://github.com/Sunseeker65/FHT-Numerics),
fixed to one commit in `lakefile.toml`. GitHub Actions builds everything with Lean 4.36.0 and
Mathlib v4.36.0, and `Audit.lean` allows only the axioms `propext`, `Classical.choice`, `Quot.sound`.
One interval for C₇ needs 4 GB of memory and one for D₇ 6 GB. On a computer with 16 GB, build with
`LEAN_NUM_THREADS=3 lake build`. A statement counts as proved only if the latest run on `main` is green.

Apache License 2.0
