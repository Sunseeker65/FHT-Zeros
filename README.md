# FHT-Zeros

Lean 4 work on one open point of the ladder theorem of the
[Floquet–Hadamard project](https://github.com/Sunseeker65/Floquet-Hadamard-Theorem): what happens at
the values of n where the prefactor C₅ (sixth powers of the masses) or C₇ (eighth powers) is zero.

**The aim.** C₅ and D₅ are never both zero, and C₇ and D₇ are never both zero (`AimFive`, `AimSeven`
in `FHTZeros/Definitions.lean`). Where the zeros lie, and how many there are, is not needed.
**These two statements are not proved yet.** They are definitions.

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

The closed form of the chain comes from [FHT-Numerics](https://github.com/Sunseeker65/FHT-Numerics),
fixed to one commit in `lakefile.toml`. GitHub Actions builds everything with Lean 4.36.0 and
Mathlib v4.36.0, and `Audit.lean` allows only the axioms `propext`, `Classical.choice`, `Quot.sound`.
A statement counts as proved only if the latest run on `main` is green.

Apache License 2.0
