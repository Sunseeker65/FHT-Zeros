import FHTZeros.SevenNumber

/-!
# D₇ in real numbers

For every function Q of the chain of C₇ let Q' be its first variation under τ^n → τ^n + ε τ^(3n+2), as in
`FHTZeros.Variation`. The letter τ^n occurs with the factor ρ = e^(−iπn/2) only, so the integrand of D₇ is
a sum of cosines of π n, …, 7 π n with real functions (`d_seven_phases`).
-/

namespace FHTZeros
open Set MeasureTheory FHTNum
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

variable {n t : ℝ}

/-! ### The variations of the functions of order 7 -/

/-- The bracket of `hTwo`, and its variation. -/
noncomputable def hB (n t : ℝ) : ℝ := -8 * (av n t * mid n t) + 4 * (av n t ^ 2 * Bg n t) - 8 * lead n t
noncomputable def hBv (n t : ℝ) : ℝ := -8 * (avv n t * mid n t + av n t * midv n t) +
  4 * (2 * av n t * avv n t * Bg n t + av n t ^ 2 * Bgv n t) - 8 * leadv n t
noncomputable def hTwov (n t : ℝ) : ℝ := qn n t * hB n t + t ^ n * hBv n t
noncomputable def mTwov (n t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, hTwov n y
noncomputable def lgv (n : ℝ) : ℝ → ℝ := Lg (cThreev n)

/-- The bracket of `cE`, without the factor e^(−2t), and its variation. -/
noncomputable def yB (n t : ℝ) : ℝ := -16 * (lead n t * av n t * Bg n t) + 16 * (lead n t * mid n t) +
  8 * (av n t ^ 3 * Bg n t ^ 2) - 8 * (av n t ^ 2 * Bg n t * mid n t) - 8 * (av n t ^ 2 * lagg n t) -
  2 * (av n t * mTwo n t) - 2 * tl n t
noncomputable def yBv (n t : ℝ) : ℝ :=
  -16 * (leadv n t * av n t * Bg n t + lead n t * avv n t * Bg n t + lead n t * av n t * Bgv n t) +
  16 * (leadv n t * mid n t + lead n t * midv n t) +
  8 * (3 * av n t ^ 2 * avv n t * Bg n t ^ 2 + 2 * av n t ^ 3 * Bg n t * Bgv n t) -
  8 * (2 * av n t * avv n t * Bg n t * mid n t + av n t ^ 2 * Bgv n t * mid n t + av n t ^ 2 * Bg n t * midv n t) -
  8 * (2 * av n t * avv n t * lagg n t + av n t ^ 2 * laggv n t) -
  2 * (avv n t * mTwo n t + av n t * mTwov n t) - 2 * tlv n t
noncomputable def cY (n t : ℝ) : ℝ := t ^ n * (ex t * yB n t)
noncomputable def cYv (n t : ℝ) : ℝ := ex t * (qn n t * yB n t + t ^ n * yBv n t)

/-- The variation of Y. -/
noncomputable def yyv (n t : ℝ) : ℝ := ex t * (16 * (lead n t * leadv n t) -
  24 * (leadv n t * av n t ^ 2 * Bg n t + 2 * lead n t * av n t * avv n t * Bg n t + lead n t * av n t ^ 2 * Bgv n t) +
  16 * (leadv n t * av n t * mid n t + lead n t * avv n t * mid n t + lead n t * av n t * midv n t) +
  10 * (4 * av n t ^ 3 * avv n t * Bg n t ^ 2 + 2 * av n t ^ 4 * Bg n t * Bgv n t) -
  8 * (3 * av n t ^ 2 * avv n t * Bg n t * mid n t + av n t ^ 3 * Bgv n t * mid n t + av n t ^ 3 * Bg n t * midv n t) -
  8 * (3 * av n t ^ 2 * avv n t * lagg n t + av n t ^ 3 * laggv n t) -
  (2 * av n t * avv n t * mTwo n t + av n t ^ 2 * mTwov n t) - 2 * (avv n t * tl n t + av n t * tlv n t))

/-- The bracket of `cF`, and its variation. -/
noncomputable def fB (n t : ℝ) : ℝ := -16 * (lead n t * av n t * Bg n t ^ 2) +
  16 * (lead n t * lagg n t) + 8 * (av n t ^ 3 * Bg n t ^ 3) - 16 * (av n t ^ 2 * Bg n t * lagg n t) -
  2 * (av n t * lg n t) - 2 * (Bg n t * tl n t)
noncomputable def fBv (n t : ℝ) : ℝ :=
  -16 * (leadv n t * av n t * Bg n t ^ 2 + lead n t * avv n t * Bg n t ^ 2 + 2 * lead n t * av n t * Bg n t * Bgv n t) +
  16 * (leadv n t * lagg n t + lead n t * laggv n t) +
  8 * (3 * av n t ^ 2 * avv n t * Bg n t ^ 3 + 3 * av n t ^ 3 * Bg n t ^ 2 * Bgv n t) -
  16 * (2 * av n t * avv n t * Bg n t * lagg n t + av n t ^ 2 * Bgv n t * lagg n t + av n t ^ 2 * Bg n t * laggv n t) -
  2 * (avv n t * lg n t + av n t * lgv n t) - 2 * (Bgv n t * tl n t + Bg n t * tlv n t)
noncomputable def cFv (n t : ℝ) : ℝ := qn n t * fB n t + t ^ n * fBv n t
noncomputable def tsv (n : ℝ) : ℝ → ℝ := Tl (cFv n)

section
variable (h0 : 0 < n) (h1 : n < 1)
include h0 h1

theorem hTwov_po : Po (hTwov n) := by
  have p := p_po h0 h1
  have q := qn_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have a2 := avv_po h0 h1
  have b2 := Bgv_po h0 h1
  have m := mid_po h0 h1
  have m2 := midv_po h0 h1
  have l := lead_po h0 h1
  have l2 := leadv_po h0 h1
  unfold hTwov hB hBv
  po
theorem mTwov_po : Po (mTwov n) := (hTwov_po h0 h1).prim
theorem mTwov_der (t : ℝ) : HasDerivAt (mTwov n) (hTwov n t) t := prim_deriv (hTwov_po h0 h1).1 t
theorem lgv_po : Po (lgv n) := Lg_po (cThreev_po h0 h1)
theorem laggv_der (t : ℝ) : HasDerivAt (laggv n) (pabv n t - 2 * laggv n t) t := Lg_der (pabv_po h0 h1) t
theorem tlv_der (t : ℝ) : HasDerivAt (tlv n) (2 * tlv n t - cThreev n t) t := Tl_der (cThreev_po h0 h1) t

theorem cY_po : Po (cY n) := by
  have p := p_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have m := mid_po h0 h1
  have l := lead_po h0 h1
  have g := lagg_po h0 h1
  have h := mTwo_po h0 h1
  have s := tl_po h0 h1
  have x := Po.expo
  unfold cY yB
  po
theorem cYv_po : Po (cYv n) := by
  have p := p_po h0 h1
  have q := qn_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have a2 := avv_po h0 h1
  have b2 := Bgv_po h0 h1
  have m := mid_po h0 h1
  have m2 := midv_po h0 h1
  have l := lead_po h0 h1
  have l2 := leadv_po h0 h1
  have g := lagg_po h0 h1
  have g2 := laggv_po h0 h1
  have h := mTwo_po h0 h1
  have h2 := mTwov_po h0 h1
  have s := tl_po h0 h1
  have s2 := tlv_po h0 h1
  have x := Po.expo
  unfold cYv yB yBv
  po
theorem cFv_po : Po (cFv n) := by
  have p := p_po h0 h1
  have q := qn_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have a2 := avv_po h0 h1
  have b2 := Bgv_po h0 h1
  have l := lead_po h0 h1
  have l2 := leadv_po h0 h1
  have g := lagg_po h0 h1
  have g2 := laggv_po h0 h1
  have h := lg_po h0 h1
  have h2 := lgv_po h0 h1
  have s := tl_po h0 h1
  have s2 := tlv_po h0 h1
  unfold cFv fB fBv
  po
theorem tsv_po : Po (tsv n) := Tl_po (cFv_po h0 h1)
theorem yyv_po : Po (yyv n) := by
  have a := av_po h0 h1
  have b := b_po h0 h1
  have a2 := avv_po h0 h1
  have b2 := Bgv_po h0 h1
  have m := mid_po h0 h1
  have m2 := midv_po h0 h1
  have l := lead_po h0 h1
  have l2 := leadv_po h0 h1
  have g := lagg_po h0 h1
  have g2 := laggv_po h0 h1
  have h := mTwo_po h0 h1
  have h2 := mTwov_po h0 h1
  have s := tl_po h0 h1
  have s2 := tlv_po h0 h1
  have x := Po.expo
  unfold yyv
  po

/-! ### The tails -/

theorem Tl_xx (t : ℝ) : Tl (cTwo n) t = -1 * xx n t := by
  have z := xx_po h0 h1
  refine Tl_of (f := fun t => -1 * xx n t) (by po) (cTwo_po h0 h1) (fun t => ?_) t
  have a' := av_deriv h0 t
  have b' := b_deriv h0 t
  have m' := mid_deriv h0 h1 t
  have l' := lead_der h0 h1 t
  have x' := ex_deriv t
  unfold xx
  refine HasDerivAt.congr_deriv (by dr) ?_
  unfold cTwo pab
  push_cast
  ring

theorem Tl_yy (t : ℝ) : Tl (cY n) t = yy n t := by
  refine Tl_of (f := yy n) (yy_po h0 h1) (cY_po h0 h1) (fun t => ?_) t
  have a' := av_deriv h0 t
  have b' := b_deriv h0 t
  have m' := mid_deriv h0 h1 t
  have m2' := mTwo_der h0 h1 t
  have l' := lead_der h0 h1 t
  have r' := lagg_der h0 h1 t
  have s' := tl_der h0 h1 t
  have x' := ex_deriv t
  unfold yy
  refine HasDerivAt.congr_deriv (by dr) ?_
  unfold cY yB pab hTwo cThree
  push_cast
  ring

theorem Tl_yyv (t : ℝ) : Tl (cYv n) t = yyv n t := by
  refine Tl_of (f := yyv n) (yyv_po h0 h1) (cYv_po h0 h1) (fun t => ?_) t
  have a' := av_deriv h0 t
  have b' := b_deriv h0 t
  have m' := mid_deriv h0 h1 t
  have m2' := mTwo_der h0 h1 t
  have l' := lead_der h0 h1 t
  have r' := lagg_der h0 h1 t
  have s' := tl_der h0 h1 t
  have a2' := avv_der h0 h1 t
  have b2' := Bgv_der h0 h1 t
  have n' := midv_der h0 h1 t
  have n2' := mTwov_der h0 h1 t
  have l2' := leadv_der h0 h1 t
  have r2' := laggv_der h0 h1 t
  have s2' := tlv_der h0 h1 t
  have x' := ex_deriv t
  unfold yyv
  refine HasDerivAt.congr_deriv (by dr) ?_
  unfold cYv yB yBv pab hTwo cThree pav pabv hTwov hB hBv cThreev
  push_cast
  ring
end

/-! ### The chain of the variation, order 5 -/

theorem Lg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    Lg (fun t => f t + g t) t = Lg f t + Lg g t := by
  have e : Continuous fun y : ℝ => Real.exp (2 * y) := by fun_prop
  have e1 : Continuous fun y : ℝ => Real.exp (2 * y) * f y := e.mul hf
  have e2 : Continuous fun y : ℝ => Real.exp (2 * y) * g y := e.mul hg
  unfold Lg
  simp only [mul_add]
  rw [intervalIntegral.integral_add (e1.intervalIntegrable _ _) (e2.intervalIntegrable _ _)]
  ring
theorem Lg_smul (c : ℝ) (f : ℝ → ℝ) (t : ℝ) : Lg (fun t => c * f t) t = c * Lg f t := by
  unfold Lg
  rw [show (fun y => Real.exp (2 * y) * (c * f y)) = fun y => c * (Real.exp (2 * y) * f y) from
    funext fun y => by ring, intervalIntegral.integral_const_mul]
  ring

theorem Lg_cTwo (t : ℝ) : Lg (cTwo n) t = ex t * mTwo n t := by
  rw [show cTwo n = fun t => ex t * hTwo n t from funext fun t => by unfold cTwo hTwo; ring, Lg_ex]
  rfl
theorem Lg_cTwov (t : ℝ) : Lg (cTwov n) t = ex t * mTwov n t := by
  rw [show cTwov n = fun t => ex t * hTwov n t from funext fun t => by unfold cTwov hTwov hB hBv; ring, Lg_ex]
  rfl

theorem two_zero (h0 : 0 < n) (h1 : n < 1) : starRingEnd ℂ (twoWv n 0) =
    rot n ^ 3 * ((4 * intBv n * Kg n ^ 2 : ℝ) : ℂ) + rot n * ((4 * Kg n ^ 4 * Kgv n : ℝ) : ℂ) +
    rotI n * ((16 * intB n * Kg n * Kgv n : ℝ) : ℂ) + rotI n ^ 3 * ((6 * Kg n ^ 4 * Kgv n : ℝ) : ℂ) +
    rotI n ^ 5 * ((8 * Kg n * (Kgv n * intB n + Kg n * intBv n) : ℝ) : ℂ) +
    rotI n ^ 7 * ((-tlv n 0 : ℝ) : ℂ) := by
  have c : starRingEnd ℂ (rotI n) = rot n := by rw [rotI_eq, Complex.conj_conj]
  rw [twoWv_real h0 h1 le_rfl]
  simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, c, ← rotI_eq]
  unfold xx xxv
  rw [ex_zero, av_zero, avv_zero, leadv_zero, lead_zero h0 h1, mid_zero, b_zero,
    show midv n 0 = 0 from intervalIntegral.integral_same, show Bgv n 0 = 0 from Lg_zero _]
  push_cast
  ring

theorem twoSv_real (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) : twoSv n t =
    (ex t : ℂ) * (starRingEnd ℂ (twoWv n 0) + rotI n ^ 3 * ((8 * intBv n * mid n t : ℝ) : ℂ) +
      rotI n * ((8 * Kg n ^ 2 * Kgv n * mid n t : ℝ) : ℂ) +
      rot n * ((8 * intB n * midv n t - Kgv n * mTwo n t : ℝ) : ℂ) +
      rot n ^ 3 * ((4 * Kg n ^ 3 * midv n t + 4 * Kg n ^ 2 * Kgv n * mid n t : ℝ) : ℂ) +
      rot n ^ 5 * ((-Kg n * mTwov n t : ℝ) : ℂ)) + rot n ^ 7 * ((-lgv n t : ℝ) : ℂ) := by
  have h := var_in h0 h1 (twoZ_poc h0 h1) (twoZv_poc h0 h1) (twoWv n 0) _ _ (two_split_po h0 h1)
    (two_split h0 h1) ht
  have g : twoSv n t = waveIn n (twoWv n 0) (twoZv n) t + letterIn n (twoZ n) t := rfl
  have c1 : Continuous fun t => ex t * pav n t := ex_cont.mul (pav_po h0 h1).1
  have c2 : Continuous fun t => ex t * (t ^ n * av n t) := ex_cont.mul ((p_po h0 h1).mul (av_po h0 h1)).1
  have c3 : Continuous fun t => 8 * intB n * (ex t * pav n t) := continuous_const.mul c1
  have c4 : Continuous fun t => -Kgv n * cTwo n t := continuous_const.mul (cTwo_po h0 h1).1
  have c5 : Continuous fun t => 4 * Kg n ^ 3 * (ex t * pav n t) := continuous_const.mul c1
  have c6 : Continuous fun t => 4 * Kg n ^ 2 * Kgv n * (ex t * (t ^ n * av n t)) := continuous_const.mul c2
  have L1 : Lg (fun t => ex t * (t ^ n * av n t)) t = ex t * mid n t := Lg_ex _ _
  have L2 : Lg (fun t => ex t * pav n t) t = ex t * midv n t := Lg_ex _ _
  have L3 : Lg (fun t => 8 * intB n * (ex t * pav n t) - Kgv n * cTwo n t) t =
      ex t * (8 * intB n * midv n t - Kgv n * mTwo n t) := by
    rw [show (fun t => 8 * intB n * (ex t * pav n t) - Kgv n * cTwo n t) = fun t =>
      8 * intB n * (ex t * pav n t) + -Kgv n * cTwo n t from funext fun t => by ring,
      Lg_add c3 c4, Lg_smul, Lg_smul, L2, Lg_cTwo]
    ring
  have L4 : Lg (fun t => 4 * Kg n ^ 3 * (ex t * pav n t) + 4 * Kg n ^ 2 * Kgv n * (ex t * (t ^ n * av n t))) t =
      ex t * (4 * Kg n ^ 3 * midv n t + 4 * Kg n ^ 2 * Kgv n * mid n t) := by
    rw [Lg_add c5 c6, Lg_smul, Lg_smul, L1, L2]
    ring
  rw [g, h, Fin.sum_univ_six]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val]
  rw [L1, L3, L4, Lg_cTwov, show Lg (cThreev n) t = lgv n t from rfl]
  push_cast
  ring

/-! ### Order 7 -/

/-- The variation of `threeZ` in letters; every function is 2 f − f' for a known f. -/
noncomputable def g14 (n t : ℝ) : ℝ := 2 * tlv n 0 * (ex t * (t ^ n * av n t))
noncomputable def g12 (n t : ℝ) : ℝ := -16 * Kg n * (Kgv n * intB n + Kg n * intBv n) * (ex t * (t ^ n * av n t))
noncomputable def g10 (n t : ℝ) : ℝ := -12 * Kg n ^ 4 * Kgv n * (ex t * (t ^ n * av n t)) -
  2 * dFive n * (ex t * pav n t) + 2 * intBv n * cTwo n t
noncomputable def g8 (n t : ℝ) : ℝ := -32 * intB n * Kg n * Kgv n * (ex t * (t ^ n * av n t)) -
  16 * intB n * Kg n ^ 2 * (ex t * pav n t) + 2 * Kg n ^ 2 * Kgv n * cTwo n t
noncomputable def g6 (n t : ℝ) : ℝ := -8 * Kg n ^ 4 * Kgv n * (ex t * (t ^ n * av n t)) -
  4 * Kg n ^ 5 * (ex t * pav n t) + 2 * intB n * cTwov n t - Kgv n * cY n t
noncomputable def g4 (n t : ℝ) : ℝ := -8 * intBv n * Kg n ^ 2 * (ex t * (t ^ n * av n t)) -
  8 * intB n * Kg n ^ 2 * (ex t * pav n t) + Kgv n * Kg n ^ 2 * cTwo n t + Kg n ^ 3 * cTwov n t
noncomputable def g2 (n t : ℝ) : ℝ := -Kg n * cYv n t
noncomputable def g0 (n t : ℝ) : ℝ := -cFv n t

set_option maxHeartbeats 8000000 in
theorem three_splitv (h0 : 0 < n) (h1 : n < 1) (s : ℝ) (hs : 0 ≤ s) :
    2 * rot n * (((s ^ n : ℝ) : ℂ) * threeZv n s) - 2 * rot n ^ 3 * ((qn n s : ℂ) * threeZ n s) =
    ∑ k, (![rotI n ^ 5, rotI n ^ 3, rotI n, rot n, rot n ^ 3, rot n ^ 5, rot n ^ 7, rot n ^ 9] : Fin 8 → ℂ) k *
      ((![g14 n, g12 n, g10 n, g8 n, g6 n, g4 n, g2 n, g0 n] : Fin 8 → ℝ → ℝ) k s : ℂ) := by
  have g : threeZv n s = (zeroWv n s * twoS n s + zeroW n s * twoSv n s + oneWv n s * oneS n s + oneW n s * oneSv n s +
    twoWv n s * zeroS n s + twoW n s * zeroSv n s) / 2 + oneZv n s * twoZ n s + oneZ n s * twoZv n s := rfl
  have gz : twoZv n s = (zeroWv n s * oneS n s + zeroW n s * oneSv n s + oneWv n s * zeroS n s +
    oneW n s * zeroSv n s) / 2 + oneZ n s * oneZv n s := rfl
  have gy : twoZ n s = (zeroW n s * oneS n s + oneW n s * zeroS n s + oneZ n s ^ 2) / 2 := rfl
  have gx : threeZ n s = (zeroW n s * twoS n s + oneW n s * oneS n s + twoW n s * zeroS n s) / 2 +
    oneZ n s * twoZ n s := rfl
  rw [g, gx, gz, gy, twoSv_real h0 h1 hs, two_zero h0 h1, twoWv_real h0 h1 hs, twoS_real h0 h1 hs, uFive_conj h0 h1,
    twoW_real h0 h1 hs, zeroWv_real h0 h1 hs, zeroSv_real h0 h1 hs, oneZv_real h0 h1 hs, oneWv_real h0 h1 hs,
    oneSv_real h0 h1 hs, oneS_real h0 h1 hs, oneW_real h0 h1 hs, oneZ_real h0 h1 hs, zeroW_eq,
    zeroS_eq, ← av_eq h0 h1 hs, show Cg n s = ex s * Kg n from rfl, intC_eq h0 h1, Fin.sum_univ_eight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val]
  rw [rotI_inv]
  have r := rot_ne (n := n)
  unfold g14 g12 g10 g8 g6 g4 g2 g0 cTwo cTwov cY cYv cFv yB yBv fB fBv pav xx xxv
  push_cast
  field_simp
  ring

theorem three_splitv_po (h0 : 0 < n) (h1 : n < 1) :
    ∀ k, Po ((![g14 n, g12 n, g10 n, g8 n, g6 n, g4 n, g2 n, g0 n] : Fin 8 → ℝ → ℝ) k) := by
  have q1 : Po fun t => ex t * (t ^ n * av n t) := Po.expo.mul ((p_po h0 h1).mul (av_po h0 h1))
  have q2 : Po fun t => ex t * pav n t := Po.expo.mul (pav_po h0 h1)
  have c := cTwo_po h0 h1
  have c' := cTwov_po h0 h1
  have y := cY_po h0 h1
  have y' := cYv_po h0 h1
  have f := cFv_po h0 h1
  intro k
  fin_cases k
  · exact q1.smul _
  · exact q1.smul _
  · exact ((q1.smul _).sub (q2.smul _)).add (c.smul _)
  · exact ((q1.smul _).sub (q2.smul _)).add (c.smul _)
  · exact (((q1.smul _).sub (q2.smul _)).add (c'.smul _)).sub (y.smul _)
  · exact (((q1.smul _).sub (q2.smul _)).add (c.smul _)).add (c'.smul _)
  · exact y'.smul _
  · have e : g0 n = fun t => -1 * cFv n t := funext fun t => by unfold g0; ring
    show Po (g0 n)
    rw [e]
    exact f.smul _

theorem Tl_add {f g : ℝ → ℝ} (hf : Po f) (hg : Po g) (t : ℝ) : Tl (fun t => f t + g t) t = Tl f t + Tl g t := by
  have e1 : Continuous fun y : ℝ => ex y * f y := ex_cont.mul hf.1
  have e2 : Continuous fun y : ℝ => ex y * g y := ex_cont.mul hg.1
  unfold Tl
  simp only [mul_add]
  rw [intervalIntegral.integral_add (e1.intervalIntegrable _ _) (e2.intervalIntegrable _ _),
    integral_add hf.integrable hg.integrable]
  ring

theorem Tl_sum4 {f1 f2 f3 f4 : ℝ → ℝ} (h1 : Po f1) (h2 : Po f2) (h3 : Po f3) (h4 : Po f4) (a b c d t : ℝ) :
    Tl (fun t => a * f1 t + b * f2 t + c * f3 t + d * f4 t) t = a * Tl f1 t + b * Tl f2 t + c * Tl f3 t + d * Tl f4 t := by
  rw [Tl_add (((h1.smul a).add (h2.smul b)).add (h3.smul c)) (h4.smul d),
    Tl_add ((h1.smul a).add (h2.smul b)) (h3.smul c), Tl_add (h1.smul a) (h2.smul b), Tl_smul, Tl_smul, Tl_smul, Tl_smul]

theorem threeZv_poc (h0 : 0 < n) (h1 : n < 1) : PoC (threeZv n) := by
  have a := av_po h0 h1
  have b := b_po h0 h1
  have a2 := avv_po h0 h1
  have b2 := Bgv_po h0 h1
  have m := mid_po h0 h1
  have m2 := midv_po h0 h1
  have mt := mTwo_po h0 h1
  have mt2 := mTwov_po h0 h1
  have l := lead_po h0 h1
  have l2 := leadv_po h0 h1
  have g := lagg_po h0 h1
  have g2 := laggv_po h0 h1
  have g5 := lg_po h0 h1
  have g52 := lgv_po h0 h1
  have s := tl_po h0 h1
  have s2 := tlv_po h0 h1
  have xq := xx_po h0 h1
  have xq2 := xxv_po h0 h1
  have x := Po.expo
  have w0 : PoC (zeroW n) := PoC.congr ((PoC.const (-2 * rot n)).mul (PoC.real a))
    fun s hs => by rw [zeroW_eq, av_eq h0 h1 hs]
  have s0 : PoC (zeroS n) := PoC.congr (((PoC.const (-2 * rotI n)).mul
    (PoC.real (f := fun s => ex s * Kg n) (by po))).add ((PoC.const (-2 * rot n)).mul (PoC.real b)))
    fun s hs => by rw [zeroS_eq, show Cg n s = ex s * Kg n from rfl]; ring
  have w1 : PoC (oneW n) := PoC.congr ((PoC.const (2 * rot n)).mul
    ((PoC.real (f := fun t => Kg n * (ex t * (av n t * av n t))) (by po)).add
      ((PoC.const (rot n ^ 2)).mul (PoC.real (f := fun t => 2 * lead n t) (by po)))))
    fun s hs => oneW_real h0 h1 hs
  have s1 : PoC (oneS n) := PoC.congr (((PoC.real x).mul ((PoC.const (4 * rotI n ^ 3 * (intB n : ℂ) +
    4 * rotI n * (intC n : ℂ))).add ((PoC.const (4 * rot n)).mul
      (PoC.real (f := fun t => Kg n * mid n t) (by po))))).add
      ((PoC.const (4 * rot n ^ 3)).mul (PoC.real g))) fun s hs => oneS_real h0 h1 hs
  have w2 : PoC (twoW n) := PoC.congr ((((PoC.const (rotI n)).mul
    (PoC.real (f := fun t => -4 * intB n * (ex t * av n t ^ 2)) (by po))).add
    ((PoC.const (rot n)).mul (PoC.real (f := fun t => -2 * Kg n ^ 3 * (ex t * av n t ^ 2)) (by po)))).add
    ((PoC.const (rot n ^ 3)).mul (PoC.real (f := fun t => -Kg n * (4 * (ex t * av n t ^ 2 * mid n t) +
      8 * (ex t * av n t * lead n t) - 4 * (ex t * av n t ^ 3 * Bg n t))) (by po))) |>.add
    ((PoC.const (rot n ^ 5)).mul (PoC.real s))) fun s hs => twoW_real h0 h1 hs
  have s2' : PoC (twoS n) := PoC.congr (((PoC.real x).mul (((PoC.const (starRingEnd ℂ (uFive n))).add
    ((PoC.const (rotI n)).mul (PoC.real (f := fun t => -8 * intB n * mid n t) (by po)))).add
    ((PoC.const (rot n)).mul (PoC.real (f := fun t => -4 * Kg n ^ 3 * mid n t) (by po))) |>.add
    ((PoC.const (rot n ^ 3)).mul (PoC.real (f := fun t => Kg n * mTwo n t) (by po))))).add
    ((PoC.const (rot n ^ 5)).mul (PoC.real g5))) fun s hs => twoS_real h0 h1 hs
  have w0' : PoC (zeroWv n) := PoC.congr ((PoC.const (2 * rot n ^ 3)).mul (PoC.real a2))
    fun s hs => zeroWv_real h0 h1 hs
  have s0' : PoC (zeroSv n) := PoC.congr (((PoC.const (2 * rotI n ^ 3)).mul
    (PoC.real (f := fun s => Kgv n * ex s) (by po))).add
      ((PoC.const (2 * rot n ^ 3)).mul (PoC.real b2))) fun s hs => zeroSv_real h0 h1 hs
  have w1' : PoC (oneWv n) := PoC.congr ((((PoC.const (rotI n)).mul
    (PoC.real (f := fun t => -2 * Kgv n * (ex t * av n t ^ 2)) (by po))).add
    ((PoC.const (rot n ^ 3)).mul
      (PoC.real (f := fun t => -4 * Kg n * (ex t * av n t * avv n t)) (by po)))).add
    ((PoC.const (rot n ^ 5)).mul (PoC.real (f := fun t => -4 * leadv n t) (by po))))
    fun s hs => oneWv_real h0 h1 hs
  have s1' : PoC (oneSv n) := PoC.congr ((((((((PoC.const (rotI n ^ 5)).mul
    (PoC.real (f := fun t => -4 * intBv n * ex t) (by po))).add
    ((PoC.const (rotI n ^ 3)).mul
      (PoC.real (f := fun t => -4 * Kg n ^ 2 * Kgv n * ex t) (by po)))).add
    ((PoC.const (rotI n)).mul
      (PoC.real (f := fun t => -4 * Kgv n * (ex t * mid n t)) (by po)))).add
    ((PoC.const (rot n)).mul
      (PoC.real (f := fun t => -2 * Kgv n * Kg n ^ 2 * ex t) (by po)))).add
    ((PoC.const (rot n ^ 3)).mul
      (PoC.real (f := fun t => -4 * Kg n * (ex t * midv n t)) (by po)))).add
    ((PoC.const (rot n ^ 5)).mul (PoC.real (f := fun t => -4 * laggv n t) (by po)))))
    fun s hs => oneSv_real h0 h1 hs
  have w2' : PoC (twoWv n) := PoC.congr (((((((PoC.const (rotI n ^ 3)).mul
    (PoC.real (f := fun t => 4 * intBv n * (ex t * av n t ^ 2)) (by po))).add
    ((PoC.const (rotI n)).mul (PoC.real (f := fun t => 4 * Kg n ^ 2 * Kgv n * (ex t * av n t ^ 2)) (by po)))).add
    ((PoC.const (rot n)).mul
      (PoC.real (f := fun t => 8 * intB n * (ex t * av n t * avv n t) + Kgv n * xx n t) (by po)))).add
    ((PoC.const (rot n ^ 3)).mul (PoC.real (f := fun t => 4 * Kg n ^ 3 * (ex t * av n t * avv n t) +
      2 * Kg n ^ 2 * Kgv n * (ex t * av n t ^ 2)) (by po)))).add
    ((PoC.const (rot n ^ 5)).mul (PoC.real (f := fun t => Kg n * xxv n t) (by po)))).add
    ((PoC.const (-rot n ^ 7)).mul (PoC.real s2))) fun s hs => by
      rw [twoWv_real h0 h1 hs]
      push_cast
      ring
  have s2v : PoC (twoSv n) := PoC.congr (((PoC.real x).mul (((((PoC.const (starRingEnd ℂ (twoWv n 0))).add
    ((PoC.const (rotI n ^ 3)).mul (PoC.real (f := fun t => 8 * intBv n * mid n t) (by po)))).add
    ((PoC.const (rotI n)).mul (PoC.real (f := fun t => 8 * Kg n ^ 2 * Kgv n * mid n t) (by po)))).add
    ((PoC.const (rot n)).mul (PoC.real (f := fun t => 8 * intB n * midv n t - Kgv n * mTwo n t) (by po)))).add
    ((PoC.const (rot n ^ 3)).mul
      (PoC.real (f := fun t => 4 * Kg n ^ 3 * midv n t + 4 * Kg n ^ 2 * Kgv n * mid n t) (by po))) |>.add
    ((PoC.const (rot n ^ 5)).mul (PoC.real (f := fun t => -Kg n * mTwov n t) (by po))))).add
    ((PoC.const (-rot n ^ 7)).mul (PoC.real g52))) fun s hs => by
      rw [twoSv_real h0 h1 hs]
      push_cast
      ring
  refine PoC.congr (((((((((w0'.mul s2').add (w0.mul s2v)).add (w1'.mul s1)).add (w1.mul s1')).add
    (w2'.mul s0)).add (w2.mul s0')).mul (PoC.const (1 / 2))).add ((oneZv_poc h0 h1).mul (twoZ_poc h0 h1))).add
    ((oneZ_poc h0 h1).mul (twoZv_poc h0 h1))) fun s hs => ?_
  show (zeroWv n s * twoS n s + zeroW n s * twoSv n s + oneWv n s * oneS n s + oneW n s * oneSv n s +
    twoWv n s * zeroS n s + twoW n s * zeroSv n s) / 2 + oneZv n s * twoZ n s + oneZ n s * twoZv n s = _
  ring

/-- The tails of the eight functions. -/
theorem tails (h0 : 0 < n) (h1 : n < 1) (t : ℝ) :
    Tl (g14 n) t = tlv n 0 * (ex t * av n t ^ 2) ∧
    Tl (g12 n) t = -8 * Kg n * (Kgv n * intB n + Kg n * intBv n) * (ex t * av n t ^ 2) ∧
    Tl (g10 n) t = -(6 * Kg n ^ 4 * Kgv n * (ex t * av n t ^ 2) + 2 * dFive n * (ex t * av n t * avv n t) +
      2 * intBv n * xx n t) ∧
    Tl (g8 n) t = -(16 * intB n * Kg n * Kgv n * (ex t * av n t ^ 2) +
      16 * intB n * Kg n ^ 2 * (ex t * av n t * avv n t) + 2 * Kg n ^ 2 * Kgv n * xx n t) ∧
    Tl (g6 n) t = -(4 * Kg n ^ 4 * Kgv n * (ex t * av n t ^ 2) + 4 * Kg n ^ 5 * (ex t * av n t * avv n t) +
      2 * intB n * xxv n t + Kgv n * yy n t) ∧
    Tl (g4 n) t = -(4 * intBv n * Kg n ^ 2 * (ex t * av n t ^ 2) +
      8 * intB n * Kg n ^ 2 * (ex t * av n t * avv n t) + Kgv n * Kg n ^ 2 * xx n t + Kg n ^ 3 * xxv n t) ∧
    Tl (g2 n) t = -(Kg n * yyv n t) ∧ Tl (g0 n) t = -tsv n t := by
  have q1 : Po fun t => ex t * (t ^ n * av n t) := Po.expo.mul ((p_po h0 h1).mul (av_po h0 h1))
  have q2 : Po fun t => ex t * pav n t := Po.expo.mul (pav_po h0 h1)
  have c := cTwo_po h0 h1
  have c' := cTwov_po h0 h1
  have y := cY_po h0 h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show g14 n = fun t => 2 * tlv n 0 * (ex t * (t ^ n * av n t)) from rfl, Tl_smul, Tl_exa h0 h1]
    ring
  · rw [show g12 n = fun t => -16 * Kg n * (Kgv n * intB n + Kg n * intBv n) * (ex t * (t ^ n * av n t)) from rfl,
      Tl_smul, Tl_exa h0 h1]
    ring
  · rw [show g10 n = fun t => -12 * Kg n ^ 4 * Kgv n * (ex t * (t ^ n * av n t)) + -2 * dFive n * (ex t * pav n t) +
      2 * intBv n * cTwo n t + 0 * cTwo n t from funext fun t => by unfold g10; ring,
      Tl_sum4 q1 q2 c c, Tl_exa h0 h1, Tl_expa h0 h1, Tl_xx h0 h1]
    ring
  · rw [show g8 n = fun t => -32 * intB n * Kg n * Kgv n * (ex t * (t ^ n * av n t)) +
      -16 * intB n * Kg n ^ 2 * (ex t * pav n t) + 2 * Kg n ^ 2 * Kgv n * cTwo n t + 0 * cTwo n t from
      funext fun t => by unfold g8; ring,
      Tl_sum4 q1 q2 c c, Tl_exa h0 h1, Tl_expa h0 h1, Tl_xx h0 h1]
    ring
  · rw [show g6 n = fun t => -8 * Kg n ^ 4 * Kgv n * (ex t * (t ^ n * av n t)) + -4 * Kg n ^ 5 * (ex t * pav n t) +
      2 * intB n * cTwov n t + -Kgv n * cY n t from funext fun t => by unfold g6; ring,
      Tl_sum4 q1 q2 c' y, Tl_exa h0 h1, Tl_expa h0 h1, Tl_cTwov h0 h1, Tl_yy h0 h1]
    ring
  · rw [show g4 n = fun t => -8 * intBv n * Kg n ^ 2 * (ex t * (t ^ n * av n t)) +
      -8 * intB n * Kg n ^ 2 * (ex t * pav n t) + Kgv n * Kg n ^ 2 * cTwo n t + Kg n ^ 3 * cTwov n t from
      funext fun t => by unfold g4; ring,
      Tl_sum4 q1 q2 c c', Tl_exa h0 h1, Tl_expa h0 h1, Tl_xx h0 h1, Tl_cTwov h0 h1]
    ring
  · rw [show g2 n = fun t => -Kg n * cYv n t from rfl, Tl_smul, Tl_yyv h0 h1]
    ring
  · rw [show g0 n = fun t => -1 * cFv n t from funext fun t => by unfold g0; ring, Tl_smul]
    unfold tsv
    ring

theorem threeWv_real (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) : threeWv n t =
    rotI n ^ 5 * ((Tl (g14 n) t : ℝ) : ℂ) + rotI n ^ 3 * ((Tl (g12 n) t : ℝ) : ℂ) +
    rotI n * ((Tl (g10 n) t : ℝ) : ℂ) + rot n * ((Tl (g8 n) t : ℝ) : ℂ) + rot n ^ 3 * ((Tl (g6 n) t : ℝ) : ℂ) +
    rot n ^ 5 * ((Tl (g4 n) t : ℝ) : ℂ) + rot n ^ 7 * ((Tl (g2 n) t : ℝ) : ℂ) +
    rot n ^ 9 * ((Tl (g0 n) t : ℝ) : ℂ) := by
  have h := var_out h0 h1 (threeZ_poc h0 h1) (threeZv_poc h0 h1) _ _ (three_splitv_po h0 h1)
    (three_splitv h0 h1) ht
  have g : threeWv n t = waveOut n (threeZv n) t + letterOut n (threeZ n) t := rfl
  rw [g, h, Fin.sum_univ_eight]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val]

theorem phase_alg_nine (i r a b c d e f g j : ℂ) (h : r * i = 1) :
    i ^ 9 * (i ^ 5 * a + i ^ 3 * b + i * c + r * d + r ^ 3 * e + r ^ 5 * f + r ^ 7 * g + r ^ 9 * j) =
      i ^ 14 * a + i ^ 12 * b + i ^ 10 * c + i ^ 8 * d + i ^ 6 * e + i ^ 4 * f + i ^ 2 * g + j := by
  have h3 : r ^ 3 * i ^ 3 = 1 := by rw [← mul_pow, h, one_pow]
  have h5 : r ^ 5 * i ^ 5 = 1 := by rw [← mul_pow, h, one_pow]
  have h7 : r ^ 7 * i ^ 7 = 1 := by rw [← mul_pow, h, one_pow]
  have h9 : r ^ 9 * i ^ 9 = 1 := by rw [← mul_pow, h, one_pow]
  linear_combination i ^ 8 * d * h + i ^ 6 * e * h3 + i ^ 4 * f * h5 + i ^ 2 * g * h7 + j * h9

/-- **The integrand of D₇ in real numbers**, for all n between 0 and 1. -/
theorem d_seven_phases (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) : dSevenDensity n t =
    Real.cos (7 * (Real.pi * n)) * (-tlv n 0 * (ex t * av n t ^ 2)) +
    Real.cos (6 * (Real.pi * n)) * (8 * Kg n * (Kgv n * intB n + Kg n * intBv n) * (ex t * av n t ^ 2)) +
    Real.cos (5 * (Real.pi * n)) * (6 * Kg n ^ 4 * Kgv n * (ex t * av n t ^ 2) +
      2 * dFive n * (ex t * av n t * avv n t) + 2 * intBv n * xx n t) +
    Real.cos (4 * (Real.pi * n)) * (16 * intB n * Kg n * Kgv n * (ex t * av n t ^ 2) +
      16 * intB n * Kg n ^ 2 * (ex t * av n t * avv n t) + 2 * Kg n ^ 2 * Kgv n * xx n t) +
    Real.cos (3 * (Real.pi * n)) * (4 * Kg n ^ 4 * Kgv n * (ex t * av n t ^ 2) +
      4 * Kg n ^ 5 * (ex t * av n t * avv n t) + 2 * intB n * xxv n t + Kgv n * yy n t) +
    Real.cos (2 * (Real.pi * n)) * (4 * intBv n * Kg n ^ 2 * (ex t * av n t ^ 2) +
      8 * intB n * Kg n ^ 2 * (ex t * av n t * avv n t) + Kgv n * Kg n ^ 2 * xx n t + Kg n ^ 3 * xxv n t) +
    Real.cos (Real.pi * n) * (Kg n * yyv n t) + tsv n t := by
  have a14 : ((14 : ℕ) : ℝ) * (Real.pi * n / 2) = 7 * (Real.pi * n) := by push_cast; ring
  have a12 : ((12 : ℕ) : ℝ) * (Real.pi * n / 2) = 6 * (Real.pi * n) := by push_cast; ring
  have a10 : ((10 : ℕ) : ℝ) * (Real.pi * n / 2) = 5 * (Real.pi * n) := by push_cast; ring
  have a8 : ((8 : ℕ) : ℝ) * (Real.pi * n / 2) = 4 * (Real.pi * n) := by push_cast; ring
  have a6 : ((6 : ℕ) : ℝ) * (Real.pi * n / 2) = 3 * (Real.pi * n) := by push_cast; ring
  have a4 : ((4 : ℕ) : ℝ) * (Real.pi * n / 2) = 2 * (Real.pi * n) := by push_cast; ring
  have a2 : ((2 : ℕ) : ℝ) * (Real.pi * n / 2) = Real.pi * n := by push_cast; ring
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := tails h0 h1 t
  unfold dSevenDensity
  rw [threeWv_real h0 h1 ht, phase_alg_nine _ _ _ _ _ _ _ _ _ _ (rot_mul_rotI n)]
  simp only [Complex.add_re, phase_re, Complex.ofReal_re, a14, a12, a10, a8, a6, a4, a2]
  rw [t1, t2, t3, t4, t5, t6, t7, t8]
  ring

end FHTZeros
