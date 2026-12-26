import FHTZeros.Definitions

/-!
# C₅ is a sum of four cosines with positive integrands

On the axis the integrand of C₅ is, for every n between 0 and 1,

  cos(3πn) f₃ + cos(2πn) f₂ + cos(πn) f₁ + f₀,

and the four functions f₀, …, f₃ are ≥ 0 (`five_phases`, `phases_nonneg`). No complex number is left.
-/

namespace FHTZeros
open Set MeasureTheory FHTNum
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

variable {n t : ℝ}

theorem phase_alg (i r a b c d : ℂ) (h : r * i = 1) :
    i ^ 5 * (i * a + r * b + r ^ 3 * c + r ^ 5 * d) = i ^ 6 * a + i ^ 4 * b + i ^ 2 * c + d := by
  linear_combination (i ^ 4 * b + i ^ 2 * c * ((r * i) ^ 2 + r * i + 1) +
    d * ((r * i) ^ 4 + (r * i) ^ 3 + (r * i) ^ 2 + r * i + 1)) * h

theorem phase_re (n : ℝ) (k : ℕ) (x : ℝ) :
    (rotI n ^ k * (x : ℂ)).re = Real.cos ((k : ℝ) * (Real.pi * n / 2)) * x := by
  have h : (rotI n ^ k).re = Real.cos ((k : ℝ) * (Real.pi * n / 2)) :=
    congrArg Complex.re (rotI_pow n k)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, h]

/-- The function with cos(3πn). -/
noncomputable def fThree (n t : ℝ) : ℝ := 4 * intB n * (ex t * av n t ^ 2)
/-- The function with cos(2πn). -/
noncomputable def fTwo (n t : ℝ) : ℝ := 2 * Kg n ^ 3 * (ex t * av n t ^ 2)
/-- The function with cos(πn). -/
noncomputable def fOne (n t : ℝ) : ℝ := Kg n * (4 * (ex t * av n t ^ 2 * mid n t) +
  8 * (ex t * av n t * lead n t) - 4 * (ex t * av n t ^ 3 * Bg n t))
/-- The function without a cosine. -/
noncomputable def fZero (n t : ℝ) : ℝ := -tl n t

/-- **The integrand of C₅ in real numbers**, for all n between 0 and 1. -/
theorem five_phases (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) :
    cFiveDensity n t = Real.cos (3 * (Real.pi * n)) * fThree n t +
      Real.cos (2 * (Real.pi * n)) * fTwo n t + Real.cos (Real.pi * n) * fOne n t + fZero n t := by
  have a6 : ((6 : ℕ) : ℝ) * (Real.pi * n / 2) = 3 * (Real.pi * n) := by push_cast; ring
  have a4 : ((4 : ℕ) : ℝ) * (Real.pi * n / 2) = 2 * (Real.pi * n) := by push_cast; ring
  have a2 : ((2 : ℕ) : ℝ) * (Real.pi * n / 2) = Real.pi * n := by push_cast; ring
  unfold cFiveDensity
  rw [twoW_real h0 h1 ht, phase_alg _ _ _ _ _ _ (rot_mul_rotI n), Complex.add_re, Complex.add_re,
    Complex.add_re, phase_re, phase_re, phase_re, Complex.ofReal_re, a6, a4, a2]
  unfold fThree fTwo fOne fZero
  ring

theorem av_pos (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) : 0 < av n t :=
  (K_pos h0).trans_le (av_ge h0 h1 ht)

theorem mid_nonneg (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) : 0 ≤ mid n t := by
  unfold mid
  exact intervalIntegral.integral_nonneg ht fun y hy =>
    mul_nonneg (Real.rpow_nonneg hy.1 n) (av_pos h0 h1 hy.1).le

theorem cThree_nonpos (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) : cThree n t ≤ 0 := by
  have a := av_pos h0 h1 ht
  have b := B_nonneg h0 ht
  have p := Real.rpow_nonneg ht n
  have l := mul_le_mul_of_nonneg_right (lead_ge h0 h1 ht) b
  have g : 0 ≤ lagg n t := le_trans (by positivity) (lagg_ge h0 h1 ht)
  have q1 : 0 ≤ av n t * lagg n t := mul_nonneg a.le g
  have q2 : 0 ≤ av n t * av n t * av n t * Bg n t := by positivity
  unfold cThree
  refine mul_nonpos_of_nonneg_of_nonpos p ?_
  linarith

/-- The four functions are never negative. -/
theorem phases_nonneg (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) :
    0 ≤ fThree n t ∧ 0 ≤ fTwo n t ∧ 0 ≤ fOne n t ∧ 0 ≤ fZero n t := by
  have K := K_pos h0
  have a := av_pos h0 h1 ht
  have e := ex_pos t
  have b := B_nonneg h0 ht
  have m := mid_nonneg h0 h1 ht
  have i : 0 ≤ intB n := by
    have h := intB_ge h0 h1
    have k := pow_pos K 3
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fThree
    positivity
  · unfold fTwo
    positivity
  · have l := mul_le_mul_of_nonneg_left (lead_ge h0 h1 ht) (mul_pos e a).le
    have q1 : 0 ≤ ex t * av n t ^ 2 * mid n t := by positivity
    have q2 : 0 ≤ ex t * av n t ^ 4 := by positivity
    unfold fOne
    refine mul_nonneg K.le ?_
    linarith
  · have h := tail_eq (cThree_po h0 h1) ht
    have s : ∫ y in Ioi (0 : ℝ), ex y * cThree n (t + y) ≤ 0 :=
      setIntegral_nonpos measurableSet_Ioi fun y hy =>
        mul_nonpos_of_nonneg_of_nonpos (ex_pos y).le
          (cThree_nonpos h0 h1 (add_nonneg ht (mem_Ioi.mp hy).le))
    unfold fZero tl
    rw [← h]
    linarith

end FHTZeros
