import FHTNumerics

/-!
# Definitions and the aim

At a zero of the prefactor C₅ or C₇ the ladder theorem needs one number more, D₅ or D₇. Neither the
position nor the number of the zeros matters. All that is needed is: **C and D are never both zero.**
`AimFive` and `AimSeven` state exactly this. They are definitions, not theorems: the aim of this
repository is to prove them.

The chain `waveOut`, `waveIn`, `zeroW`, …, `threeZ` on the axis s = −iτ comes from
`FHTNumerics.Definitions`. New is its first variation under s^n → s^n (1 + ε s^(2β)), β = n + 1. On
the axis the additional letter is s^(n+2β) = −ρ³ τ^(3n+2), with ρ = e^(−iπn/2).

`dil`, `Dl` and `Audible` are copied word for word from `FHTN541Remover` and `FHTN546Peel` of
`FHT.lean`. `Audible P η` means that the finite part of ∫₀^∞ r^(2−P) η(r) dr is not zero.
-/

namespace FHTZeros
open Set MeasureTheory FHTNum
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-! ### Copied from FHT.lean, N541 and N546 -/

noncomputable def dil (g : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t / 2) - (1 / 2 : ℝ) ^ g * f t

/-- The steps of a list of exponents, one after the other. -/
noncomputable def Dl : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f => f
  | g :: L, f => Dl L (dil g f)

/-- After some list of steps the integral of the profile converges and is not zero. -/
def Audible (P : ℝ) (η : ℝ → ℝ) : Prop := ∃ L : List ℝ,
  IntegrableOn (fun r : ℝ => r ^ 2 * (r ^ (-P) * Dl L η r)) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), r ^ 2 * (r ^ (-P) * Dl L η r) ≠ 0

/-! ### The first variation of the chain -/

/-- The additional letter in the wave from the late vacuum. -/
noncomputable def letterOut (n : ℝ) (z : ℝ → ℂ) (τ : ℝ) : ℂ :=
  -(2 * rot n ^ 3) *
    ∫ x in Ioi (0 : ℝ), ((Real.exp (-(2 * x)) * (τ + x) ^ (3 * n + 2) : ℝ) : ℂ) * z (τ + x)

/-- The additional letter in the continued conjugate wave. -/
noncomputable def letterIn (n : ℝ) (z : ℝ → ℂ) (τ : ℝ) : ℂ :=
  -(2 * rot n ^ 3) * ((Real.exp (-(2 * τ)) : ℝ) : ℂ) *
    ∫ y in (0 : ℝ)..τ, ((Real.exp (2 * y) * y ^ (3 * n + 2) : ℝ) : ℂ) * z y

noncomputable def zeroWv (n : ℝ) : ℝ → ℂ := letterOut n zeroZ
noncomputable def zeroSv (n : ℝ) : ℝ → ℂ := fun τ =>
  waveIn n (zeroWv n 0) (fun _ => 0) τ + letterIn n zeroZ τ

noncomputable def oneZv (n : ℝ) : ℝ → ℂ := fun τ =>
  (zeroWv n τ * zeroS n τ + zeroW n τ * zeroSv n τ) / 2
noncomputable def oneWv (n : ℝ) : ℝ → ℂ := fun τ => waveOut n (oneZv n) τ + letterOut n (oneZ n) τ
noncomputable def oneSv (n : ℝ) : ℝ → ℂ := fun τ =>
  waveIn n (oneWv n 0) (oneZv n) τ + letterIn n (oneZ n) τ

noncomputable def twoZv (n : ℝ) : ℝ → ℂ := fun τ =>
  (zeroWv n τ * oneS n τ + zeroW n τ * oneSv n τ + oneWv n τ * zeroS n τ + oneW n τ * zeroSv n τ) / 2 +
    oneZ n τ * oneZv n τ
noncomputable def twoWv (n : ℝ) : ℝ → ℂ := fun τ => waveOut n (twoZv n) τ + letterOut n (twoZ n) τ
noncomputable def twoSv (n : ℝ) : ℝ → ℂ := fun τ =>
  waveIn n (twoWv n 0) (twoZv n) τ + letterIn n (twoZ n) τ

noncomputable def threeW (n : ℝ) : ℝ → ℂ := waveOut n (threeZ n)
noncomputable def threeZv (n : ℝ) : ℝ → ℂ := fun τ =>
  (zeroWv n τ * twoS n τ + zeroW n τ * twoSv n τ + oneWv n τ * oneS n τ + oneW n τ * oneSv n τ +
    twoWv n τ * zeroS n τ + twoW n τ * zeroSv n τ) / 2 + oneZv n τ * twoZ n τ + oneZ n τ * twoZv n τ
noncomputable def threeWv (n : ℝ) : ℝ → ℂ := fun τ =>
  waveOut n (threeZv n) τ + letterOut n (threeZ n) τ

/-! ### The integrands of C₅, C₇, D₅, D₇ on the axis

The factor in front is the phase of (−i)^(3−pβ) for C_p and of (−i)^(3−(p+2)β) for D_p. -/

noncomputable def cFiveDensity (n τ : ℝ) : ℝ := -(rotI n ^ 5 * twoW n τ).re
noncomputable def dFiveDensity (n τ : ℝ) : ℝ := (rotI n ^ 7 * twoWv n τ).re
noncomputable def cSevenDensity (n τ : ℝ) : ℝ := (rotI n ^ 7 * threeW n τ).re
noncomputable def dSevenDensity (n τ : ℝ) : ℝ := -(rotI n ^ 9 * threeWv n τ).re

/-- q n is no whole number for the q of the list. At the excluded values a word has the power of the
signal. If q is 3, 5, 7 or 2, the numbers r of `FHTNumerics` decide there. If 4n or 6n is the whole
number, the word is purely imaginary on the real axis, but turning the path gives an additional term
from the bang, so the finite part on the axis is not C there. These values are proved separately in
`FHT.lean`, on the real axis. -/
def Free (Q : List ℕ) (n : ℝ) : Prop := ∀ q ∈ Q, ∀ z : ℤ, (q : ℝ) * n ≠ (z : ℝ)

/-- **The aim for the sixth powers**: C₅ and D₅ are never both zero. -/
def AimFive : Prop := ∀ n : ℝ, 0 < n → n < 1 → Free [2, 3, 4, 5] n →
  Audible (5 * (n + 1)) (cFiveDensity n) ∨
    (Free [2, 3, 4, 5, 6, 7] n ∧ Audible (7 * (n + 1)) (dFiveDensity n))

/-- **The aim for the eighth powers**: C₇ and D₇ are never both zero. -/
def AimSeven : Prop := ∀ n : ℝ, 0 < n → n < 1 → Free [2, 3, 4, 5, 6, 7] n →
  Audible (7 * (n + 1)) (cSevenDensity n) ∨
    (Free [2, 3, 4, 5, 6, 7, 8, 9] n ∧ Audible (9 * (n + 1)) (dSevenDensity n))

end FHTZeros
