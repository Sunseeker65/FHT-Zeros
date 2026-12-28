import FHTZeros.DFiveNumber

/-!
# C₇ in real numbers

With a = `av`, b = `Bg` and the functions `xx`, `yy`, `ts` the integrand of C₇ is, for every n between
0 and 1,

  cos 5πn · D e a² + cos 4πn · 8 I₁ K² e a² + cos 3πn · (2 I₁ X + 2 K⁵ e a²)
    + cos 2πn · (K³ X + 4 I₁ K² e a²) + cos πn · K Y + t₇      (`seven_phases`).
-/

namespace FHTZeros
open Set MeasureTheory FHTNum
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

variable {n t : ℝ}

/-- Y = e (8 l² − 24 l a² b + 16 l a mid + 10 a⁴ b² − 8 a³ b mid − 8 a³ `lagg` − a² `mTwo` − 2 a `tl`). -/
noncomputable def yy (n t : ℝ) : ℝ := ex t * (8 * lead n t ^ 2 - 24 * (lead n t * av n t ^ 2 * Bg n t) +
  16 * (lead n t * av n t * mid n t) + 10 * (av n t ^ 4 * Bg n t ^ 2) - 8 * (av n t ^ 3 * Bg n t * mid n t) -
  8 * (av n t ^ 3 * lagg n t) - av n t ^ 2 * mTwo n t - 2 * (av n t * tl n t))
/-- e^(2t) ∫_t^∞ e^(−2y) `cF`. -/
noncomputable def ts (n : ℝ) : ℝ → ℝ := Tl (cF n)

theorem ts_po (h0 : 0 < n) (h1 : n < 1) : Po (ts n) := Tl_po (cF_po h0 h1)

theorem Tl_smul {f : ℝ → ℝ} (c : ℝ) (t : ℝ) : Tl (fun t => c * f t) t = c * Tl f t := by
  unfold Tl
  rw [show (fun y => ex y * (c * f y)) = fun y => c * (ex y * f y) from funext fun y => by ring,
    integral_const_mul, intervalIntegral.integral_const_mul]
  ring

theorem Tl_cA (h0 : 0 < n) (h1 : n < 1) (t : ℝ) : Tl (cA n) t = dFive n * (ex t * av n t ^ 2) := by
  rw [show cA n = fun t => 2 * dFive n * (ex t * (t ^ n * av n t)) from rfl, Tl_smul, Tl_exa h0 h1]
  ring
theorem Tl_cB (h0 : 0 < n) (h1 : n < 1) (t : ℝ) :
    Tl (cB n) t = 8 * intB n * Kg n ^ 2 * (ex t * av n t ^ 2) := by
  rw [show cB n = fun t => 16 * intB n * Kg n ^ 2 * (ex t * (t ^ n * av n t)) from rfl, Tl_smul, Tl_exa h0 h1]
  ring

theorem xx_po (h0 : 0 < n) (h1 : n < 1) : Po (xx n) := by
  have a := av_po h0 h1
  have b := b_po h0 h1
  have m := mid_po h0 h1
  have l := lead_po h0 h1
  have x := Po.expo
  unfold xx
  po
theorem yy_po (h0 : 0 < n) (h1 : n < 1) : Po (yy n) := by
  have a := av_po h0 h1
  have b := b_po h0 h1
  have m := mid_po h0 h1
  have m2 := mTwo_po h0 h1
  have l := lead_po h0 h1
  have r := lagg_po h0 h1
  have s := tl_po h0 h1
  have x := Po.expo
  unfold yy
  po

theorem Tl_cC (h0 : 0 < n) (h1 : n < 1) (t : ℝ) :
    Tl (cC n) t = 2 * intB n * xx n t + 2 * Kg n ^ 5 * (ex t * av n t ^ 2) := by
  have a := av_po h0 h1
  have x := Po.expo
  have z := xx_po h0 h1
  refine Tl_of (f := fun t => 2 * intB n * xx n t + 2 * Kg n ^ 5 * (ex t * av n t ^ 2)) (by po)
    (cC_po h0 h1) (fun t => ?_) t
  have a' := av_deriv h0 t
  have b' := b_deriv h0 t
  have m' := mid_deriv h0 h1 t
  have l' := lead_der h0 h1 t
  have x' := ex_deriv t
  unfold xx
  refine HasDerivAt.congr_deriv (by dr) ?_
  unfold cC pab
  push_cast
  ring

theorem Tl_cD (h0 : 0 < n) (h1 : n < 1) (t : ℝ) :
    Tl (cD n) t = Kg n ^ 3 * xx n t + 4 * intB n * Kg n ^ 2 * (ex t * av n t ^ 2) := by
  have a := av_po h0 h1
  have x := Po.expo
  have z := xx_po h0 h1
  refine Tl_of (f := fun t => Kg n ^ 3 * xx n t + 4 * intB n * Kg n ^ 2 * (ex t * av n t ^ 2)) (by po)
    (cD_po h0 h1) (fun t => ?_) t
  have a' := av_deriv h0 t
  have b' := b_deriv h0 t
  have m' := mid_deriv h0 h1 t
  have l' := lead_der h0 h1 t
  have x' := ex_deriv t
  unfold xx
  refine HasDerivAt.congr_deriv (by dr) ?_
  unfold cD pab
  push_cast
  ring

theorem Tl_cE (h0 : 0 < n) (h1 : n < 1) (t : ℝ) : Tl (cE n) t = Kg n * yy n t := by
  have z := yy_po h0 h1
  refine Tl_of (f := fun t => Kg n * yy n t) (by po) (cE_po h0 h1) (fun t => ?_) t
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
  unfold cE pab hTwo cThree
  push_cast
  ring

theorem threeZ_poc (h0 : 0 < n) (h1 : n < 1) : PoC (threeZ n) := by
  have a := av_po h0 h1
  have b := b_po h0 h1
  have m := mid_po h0 h1
  have m2 := mTwo_po h0 h1
  have l := lead_po h0 h1
  have g := lagg_po h0 h1
  have s := tl_po h0 h1
  have g5 := lg_po h0 h1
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
  have s2 : PoC (twoS n) := PoC.congr (((PoC.real x).mul (((PoC.const (starRingEnd ℂ (uFive n))).add
    ((PoC.const (rotI n)).mul (PoC.real (f := fun t => -8 * intB n * mid n t) (by po)))).add
    ((PoC.const (rot n)).mul (PoC.real (f := fun t => -4 * Kg n ^ 3 * mid n t) (by po))) |>.add
    ((PoC.const (rot n ^ 3)).mul (PoC.real (f := fun t => Kg n * mTwo n t) (by po))))).add
    ((PoC.const (rot n ^ 5)).mul (PoC.real g5))) fun s hs => twoS_real h0 h1 hs
  refine PoC.congr ((((w0.mul s2).add (w1.mul s1)).add (w2.mul s0)).mul (PoC.const (1 / 2)) |>.add
    ((oneZ_poc h0 h1).mul (twoZ_poc h0 h1))) fun s hs => ?_
  show (zeroW n s * twoS n s + oneW n s * oneS n s + twoW n s * zeroS n s) / 2 + oneZ n s * twoZ n s = _
  ring

/-- The six coefficients of the letters of order 7. -/
theorem three_split (h0 : 0 < n) (h1 : n < 1) (s : ℝ) (hs : 0 ≤ s) :
    2 * rot n * (((s ^ n : ℝ) : ℂ) * threeZ n s) =
    ∑ k, (![rotI n ^ 3, rotI n, rot n, rot n ^ 3, rot n ^ 5, rot n ^ 7] : Fin 6 → ℂ) k *
      ((![cA n, cB n, cC n, cD n, cE n, cF n] : Fin 6 → ℝ → ℝ) k s : ℂ) := by
  rw [threeZ_real h0 h1 hs, Fin.sum_univ_six]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val]
  ring

theorem three_split_po (h0 : 0 < n) (h1 : n < 1) :
    ∀ k, Po ((![cA n, cB n, cC n, cD n, cE n, cF n] : Fin 6 → ℝ → ℝ) k) := by
  intro k
  fin_cases k
  · exact cA_po h0 h1
  · exact cB_po h0 h1
  · exact cC_po h0 h1
  · exact cD_po h0 h1
  · exact cE_po h0 h1
  · exact cF_po h0 h1

theorem threeW_real (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) : threeW n t =
    rotI n ^ 3 * ((dFive n * (ex t * av n t ^ 2) : ℝ) : ℂ) +
    rotI n * ((8 * intB n * Kg n ^ 2 * (ex t * av n t ^ 2) : ℝ) : ℂ) +
    rot n * ((2 * intB n * xx n t + 2 * Kg n ^ 5 * (ex t * av n t ^ 2) : ℝ) : ℂ) +
    rot n ^ 3 * ((Kg n ^ 3 * xx n t + 4 * intB n * Kg n ^ 2 * (ex t * av n t ^ 2) : ℝ) : ℂ) +
    rot n ^ 5 * ((Kg n * yy n t : ℝ) : ℂ) + rot n ^ 7 * ((ts n t : ℝ) : ℂ) := by
  have h := tail_sum (![rotI n ^ 3, rotI n, rot n, rot n ^ 3, rot n ^ 5, rot n ^ 7] : Fin 6 → ℂ) _
    (three_split_po h0 h1) ht
  have g : threeW n t = ∫ x in Ioi (0 : ℝ), 2 * rot n *
      (((Real.exp (-(2 * x)) * (t + x) ^ n : ℝ) : ℂ) * threeZ n (t + x)) := by
    rw [integral_const_mul]
    rfl
  rw [g]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_) (h.trans ?_)
  · have z := three_split h0 h1 (t + x) (by linarith [mem_Ioi.mp hx])
    show 2 * rot n * (((Real.exp (-(2 * x)) * (t + x) ^ n : ℝ) : ℂ) * threeZ n (t + x)) = _
    beta_reduce
    rw [← z, show Real.exp (-(2 * x)) = ex x from rfl, Complex.ofReal_mul]
    ring
  · rw [Fin.sum_univ_six]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val]
    rw [Tl_cA h0 h1, Tl_cB h0 h1, Tl_cC h0 h1, Tl_cD h0 h1, Tl_cE h0 h1, show Tl (cF n) t = ts n t from rfl]

/-- **The integrand of C₇ in real numbers**, for all n between 0 and 1. -/
theorem seven_phases (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) : cSevenDensity n t =
    Real.cos (5 * (Real.pi * n)) * (dFive n * (ex t * av n t ^ 2)) +
    Real.cos (4 * (Real.pi * n)) * (8 * intB n * Kg n ^ 2 * (ex t * av n t ^ 2)) +
    Real.cos (3 * (Real.pi * n)) * (2 * intB n * xx n t + 2 * Kg n ^ 5 * (ex t * av n t ^ 2)) +
    Real.cos (2 * (Real.pi * n)) * (Kg n ^ 3 * xx n t + 4 * intB n * Kg n ^ 2 * (ex t * av n t ^ 2)) +
    Real.cos (Real.pi * n) * (Kg n * yy n t) + ts n t := by
  have a10 : ((10 : ℕ) : ℝ) * (Real.pi * n / 2) = 5 * (Real.pi * n) := by push_cast; ring
  have a8 : ((8 : ℕ) : ℝ) * (Real.pi * n / 2) = 4 * (Real.pi * n) := by push_cast; ring
  have a6 : ((6 : ℕ) : ℝ) * (Real.pi * n / 2) = 3 * (Real.pi * n) := by push_cast; ring
  have a4 : ((4 : ℕ) : ℝ) * (Real.pi * n / 2) = 2 * (Real.pi * n) := by push_cast; ring
  have a2 : ((2 : ℕ) : ℝ) * (Real.pi * n / 2) = Real.pi * n := by push_cast; ring
  unfold cSevenDensity
  rw [threeW_real h0 h1 ht, phase_alg_seven _ _ _ _ _ _ _ _ (rot_mul_rotI n)]
  simp only [Complex.add_re, phase_re, Complex.ofReal_re, a10, a8, a6, a4, a2]

end FHTZeros
