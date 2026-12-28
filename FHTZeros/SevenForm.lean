import FHTZeros.FiveChain
import FHTZeros.SevenNumber

/-!
# C₇ near the bang

Every function of the chain is written with integrals in which the number of factors t^n is fixed:
`gX`, `l2`, `L3`, …, `n5`, `r5`. The digit in the name of the integrals from `L3` on is this number.
Then the integrand of C₇ splits into a part without words with one or three factors t^n, and into
cos 3πn · `o1` · e^(2t) γ + cos 2πn · `o3` · e^(2t) `L3` (`seven_form`).
-/

namespace FHTZeros.B7
open Set MeasureTheory FHTNum TM
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {n t : ℝ}

/-- ∫₀^t y^n f. -/
noncomputable def P1 (n : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, y ^ n * f y

theorem P1_zero (n : ℝ) (f : ℝ → ℝ) : P1 n f 0 = 0 := intervalIntegral.integral_same
theorem P1_cont (h0 : 0 < n) {f : ℝ → ℝ} (hf : Continuous f) : Continuous (P1 n f) := prim_cont ((pn_cont h0).mul hf)
theorem P1_der (h0 : 0 < n) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) : HasDerivAt (P1 n f) (t ^ n * f t) t :=
  prim_deriv ((pn_cont h0).mul hf) t

/-- Two functions with the same derivative and the same start agree. -/
theorem same_prim {f g d : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (d t) t) (hg : ∀ t, HasDerivAt g (d t) t)
    (h : f 0 = g 0) (t : ℝ) : f t = g t := by
  have c : ∀ t, HasDerivAt (fun t => f t - g t) 0 t := fun t => ((hf t).sub (hg t)).congr_deriv (sub_self _)
  have := is_const_of_deriv_eq_zero (fun t => (c t).differentiableAt) (fun t => (c t).deriv) t 0
  linarith

/-! ### The integrals -/

noncomputable def gX (n t : ℝ) : ℝ := gam n t * del n t
noncomputable def l2 (n t : ℝ) : ℝ := gX n t - muu n t
noncomputable def L3 (n : ℝ) : ℝ → ℝ := P1 n fun t => ex t * gX n t
noncomputable def l3 (n : ℝ) : ℝ → ℝ := P1 n fun t => up t * gX n t
noncomputable def q3 (n t : ℝ) : ℝ := 8 * l3 n t + (4 * (del n t * gX n t) + -8 * (del n t * muu n t))
noncomputable def q4 (n t : ℝ) : ℝ := -8 * (gam n t * l3 n t + L3 n t * del n t) + 4 * (gX n t * gX n t)
noncomputable def n4 (n : ℝ) : ℝ → ℝ := P1 n fun t => ex t * q3 n t
noncomputable def n5 (n : ℝ) : ℝ → ℝ := P1 n fun t => ex t * q4 n t
noncomputable def r4 (n : ℝ) : ℝ → ℝ := P1 n fun t => up t * q3 n t
noncomputable def r5 (n : ℝ) : ℝ → ℝ := P1 n fun t => up t * q4 n t
noncomputable def h4 (n t : ℝ) : ℝ := 4 * (gam n t * gX n t) + -8 * (gam n t * muu n t + L3 n t)
noncomputable def M4 (n : ℝ) : ℝ → ℝ := P1 n fun t => up t * h4 n t
noncomputable def S4 (n t : ℝ) : ℝ := 2 * (gX n t * gX n t) +
  8 * (gX n t * muu n t + -1 * (muu n t * muu n t)) + (-8 * (gam n t * l3 n t) + -1 * M4 n t)
noncomputable def R4 (n t : ℝ) : ℝ := S4 n t + (-8 * (L3 n t * del n t) + 2 * n4 n t)
noncomputable def R5 (n t : ℝ) : ℝ := -2 * (gam n t * (S4 n t + n4 n t)) +
  (16 * (L3 n t * gX n t) + 2 * n5 n t)
noncomputable def R6 (n t : ℝ) : ℝ := L3 n t * (8 * L3 n t + (16 * (gam n t * muu n t) + -24 * (gam n t * gX n t))) +
  gam n t * (gam n t * (S4 n t + 8 * (l2 n t * l2 n t)) + -2 * n5 n t)
noncomputable def c4 (n t : ℝ) : ℝ := del n t * (16 * l3 n t + -8 * (del n t * muu n t)) + -2 * r4 n t
noncomputable def c5 (n t : ℝ) : ℝ :=
  del n t * (16 * (gX n t * muu n t) + (-8 * (L3 n t * del n t) + 2 * n4 n t)) + 2 * (gam n t * r4 n t) +
    (-16 * (l3 n t * (gX n t + muu n t)) + -2 * r5 n t)
noncomputable def c6 (n t : ℝ) : ℝ := 16 * (L3 n t * (del n t * gX n t + -1 * l3 n t)) +
  gX n t * (16 * (gam n t * l3 n t) + -8 * (gX n t * gX n t)) + 2 * (del n t * n5 n t + gam n t * r5 n t)
noncomputable def cK (n t : ℝ) : ℝ := Kg n * Kg n * c4 n t + Kg n * c5 n t + c6 n t
noncomputable def n7 (n : ℝ) : ℝ → ℝ := P1 n fun t => ex t * cK n t

/-- All these functions are continuous. -/
structure Cont7 (n : ℝ) : Prop where
  X : Continuous (gX n)
  L3 : Continuous (L3 n)
  l3 : Continuous (l3 n)
  q3 : Continuous (q3 n)
  q4 : Continuous (q4 n)
  n4 : Continuous (n4 n)
  n5 : Continuous (n5 n)
  r4 : Continuous (r4 n)
  r5 : Continuous (r5 n)
  h4 : Continuous (h4 n)
  M4 : Continuous (M4 n)
  cK : Continuous (cK n)
  n7 : Continuous (n7 n)

theorem cont7 (h0 : 0 < n) : Cont7 n := by
  have g := gam_cont h0
  have d := del_cont h0
  have m := muu_cont h0
  have u := up_cont
  have e := ex_cont
  have X : Continuous (gX n) := g.mul d
  have L3' : Continuous (L3 n) := P1_cont h0 (e.mul X)
  have l3' : Continuous (l3 n) := P1_cont h0 (u.mul X)
  have q3' : Continuous (q3 n) := by unfold q3; fun_prop
  have q4' : Continuous (q4 n) := by unfold q4; fun_prop
  have n4' : Continuous (n4 n) := P1_cont h0 (e.mul q3')
  have n5' : Continuous (n5 n) := P1_cont h0 (e.mul q4')
  have r4' : Continuous (r4 n) := P1_cont h0 (u.mul q3')
  have r5' : Continuous (r5 n) := P1_cont h0 (u.mul q4')
  have h4' : Continuous (h4 n) := by unfold h4; fun_prop
  have cK' : Continuous (cK n) := by unfold cK c4 c5 c6; fun_prop
  exact ⟨X, L3', l3', q3', q4', n4', n5', r4', r5', h4', P1_cont h0 (u.mul h4'), cK', P1_cont h0 (e.mul cK')⟩

theorem P1_der2 (h0 : 0 < n) {e f : ℝ → ℝ} (he : Continuous e) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (P1 n fun t => e t * f t) (t ^ n * (e t * f t)) t := P1_der h0 (he.mul hf) t

/-! ### The functions of the chain in these integrals -/

theorem gam_der (h0 : 0 < n) (t : ℝ) : HasDerivAt (gam n) (ex t * t ^ n) t := prim_deriv (ex_cont.mul (pn_cont h0)) t
theorem del_der (h0 : 0 < n) (t : ℝ) : HasDerivAt (del n) (up t * t ^ n) t := prim_deriv (up_cont.mul (pn_cont h0)) t
theorem muu_der (h0 : 0 < n) (t : ℝ) : HasDerivAt (muu n) (up t * t ^ n * gam n t) t :=
  prim_deriv ((up_cont.mul (pn_cont h0)).mul (gam_cont h0)) t
theorem gam_zero (n : ℝ) : gam n 0 = 0 := intervalIntegral.integral_same
theorem del_zero (n : ℝ) : del n 0 = 0 := intervalIntegral.integral_same
theorem muu_zero (n : ℝ) : muu n 0 = 0 := intervalIntegral.integral_same

theorem lam_split (h0 : 0 < n) : ∀ t, lam n t = Kg n * l2 n t - L3 n t := by
  have c := cont7 h0
  refine same_prim (d := fun y => ex y * y ^ n * (gg n y * del n y)) (fun t => prim_deriv
    ((ex_cont.mul (pn_cont h0)).mul ((gg_cont h0).mul (del_cont h0))) t) (fun t => ?_) ?_
  · have g' := gam_der h0 t
    have d' := del_der h0 t
    have m' := muu_der h0 t
    have L' : HasDerivAt (L3 n) _ t := P1_der2 h0 ex_cont c.X t
    unfold l2 gX
    refine HasDerivAt.congr_deriv (by dr) ?_
    unfold gg gX
    ring
  · unfold l2 gX L3
    rw [gam_zero, muu_zero, P1_zero, show lam n 0 = 0 from intervalIntegral.integral_same]
    ring

theorem lgg_split (h0 : 0 < n) (h1 : n < 1) : ∀ t, lgg n t = Kg n * del n t ^ 2 / 2 - l3 n t := by
  have c := cont7 h0
  refine same_prim (d := fun y => Real.exp (2 * y) * pab n y) (fun t => prim_deriv
    (up_cont.mul (pab_po h0 h1).1) t) (fun t => ?_) ?_
  · have d' := del_der h0 t
    have L' : HasDerivAt (l3 n) _ t := P1_der2 h0 up_cont c.X t
    refine (((d'.fun_pow 2).const_mul (Kg n)).div_const 2 |>.sub L').congr_deriv ?_
    rw [pab_form, show Real.exp (2 * t) = up t from rfl]
    unfold gg gX
    push_cast
    ring
  · unfold l3
    rw [del_zero, P1_zero, show lgg n 0 = 0 from intervalIntegral.integral_same]
    ring

theorem cT_split (h0 : 0 < n) (h1 : n < 1) (t : ℝ) : cT n t = -8 * intB n * del n t + Kg n * q3 n t + q4 n t := by
  rw [cT_form h0 h1, lam_split h0, lgg_split h0 h1]
  unfold l2 q3 q4 gg gX
  ring

theorem cThree_eq (n t : ℝ) : cThree n t = t ^ n * cT n t := rfl

theorem nuu_split (h0 : 0 < n) (h1 : n < 1) :
    ∀ t, nuu n t = -8 * intB n * l2 n t + Kg n * n4 n t + n5 n t := by
  have c := cont7 h0
  refine same_prim (d := fun y => ex y * cThree n y) (fun t => prim_deriv
    (ex_cont.mul (cThree_po h0 h1).1) t) (fun t => ?_) ?_
  · have g' := gam_der h0 t
    have d' := del_der h0 t
    have m' := muu_der h0 t
    have a' : HasDerivAt (n4 n) _ t := P1_der2 h0 ex_cont c.q3 t
    have b' : HasDerivAt (n5 n) _ t := P1_der2 h0 ex_cont c.q4 t
    unfold l2 gX
    refine HasDerivAt.congr_deriv (by dr) ?_
    rw [cThree_eq, cT_split h0 h1]
    ring
  · unfold l2 gX n4 n5
    rw [gam_zero, muu_zero, P1_zero, P1_zero, show nuu n 0 = 0 from intervalIntegral.integral_same]
    ring

/-- ∫₀^t e^(2y) `cThree`. -/
noncomputable def lg5 (n t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, Real.exp (2 * y) * cThree n y

theorem lg_form (n t : ℝ) : lg n t = ex t * lg5 n t := rfl

theorem lg5_split (h0 : 0 < n) (h1 : n < 1) :
    ∀ t, lg5 n t = -4 * intB n * del n t ^ 2 + Kg n * r4 n t + r5 n t := by
  have c := cont7 h0
  refine same_prim (d := fun y => Real.exp (2 * y) * cThree n y) (fun t => prim_deriv
    (up_cont.mul (cThree_po h0 h1).1) t) (fun t => ?_) ?_
  · have d' := del_der h0 t
    have a' : HasDerivAt (r4 n) _ t := P1_der2 h0 up_cont c.q3 t
    have b' : HasDerivAt (r5 n) _ t := P1_der2 h0 up_cont c.q4 t
    refine HasDerivAt.congr_deriv (by dr) ?_
    rw [cThree_eq, cT_split h0 h1, show Real.exp (2 * t) = up t from rfl]
    push_cast
    ring
  · unfold r4 r5
    rw [del_zero, P1_zero, P1_zero, show lg5 n 0 = 0 from intervalIntegral.integral_same]
    ring

theorem hTwo_split (h0 : 0 < n) (h1 : n < 1) (t : ℝ) : hTwo n t = t ^ n * (up t *
    (-8 * intB n + -4 * Kg n ^ 2 * del n t + 8 * Kg n * gX n t + h4 n t)) := by
  unfold hTwo
  rw [lead_form h0 h1, mid_form h0, Bg_form, av_form, lam_split h0]
  unfold h4 l2 gg gX
  linear_combination (4 * t ^ n * up t * (Kg n - gam n t) ^ 2 * del n t) * ex_up t

theorem mTwo_split (h0 : 0 < n) (h1 : n < 1) : ∀ t, mTwo n t = -8 * intB n * del n t +
    -2 * Kg n ^ 2 * del n t ^ 2 + 8 * Kg n * l3 n t + M4 n t := by
  have c := cont7 h0
  refine same_prim (d := hTwo n) (fun t => mTwo_der h0 h1 t) (fun t => ?_) ?_
  · have d' := del_der h0 t
    have a' : HasDerivAt (l3 n) _ t := P1_der2 h0 up_cont c.X t
    have b' : HasDerivAt (M4 n) _ t := P1_der2 h0 up_cont c.h4 t
    refine HasDerivAt.congr_deriv (by dr) ?_
    rw [hTwo_split h0 h1]
    push_cast
    ring
  · unfold l3 M4
    rw [del_zero, P1_zero, P1_zero, mTwo_zero]
    ring

/-- ν₇ = ∫₀^t e^(−2y) `cF`. -/
noncomputable def nu7 (n t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, ex y * FHTNum.cF n y

theorem ts_form (n t : ℝ) : ts n t = up t * (gSeven n - nu7 n t) := rfl

theorem cF_split (h0 : 0 < n) (h1 : n < 1) (t : ℝ) : FHTNum.cF n t = t ^ n *
    (2 * dFive n * del n t + -2 * intB n * q3 n t + cK n t) := by
  have x := ex_up t
  have e1 : lead n t * av n t * Bg n t ^ 2 = (intB n - lam n t) * gg n t * del n t ^ 2 := by
    rw [lead_form h0 h1, Bg_form, av_form]
    linear_combination ((intB n - lam n t) * gg n t * del n t ^ 2 * (ex t * up t + 1)) * x
  have e2 : lead n t * lagg n t = (intB n - lam n t) * lgg n t := by
    rw [lead_form h0 h1, show lagg n t = ex t * lgg n t from rfl]
    linear_combination ((intB n - lam n t) * lgg n t) * x
  have e3 : av n t ^ 3 * Bg n t ^ 3 = gg n t ^ 3 * del n t ^ 3 := by
    have : av n t * Bg n t = gg n t * del n t := by
      rw [Bg_form, av_form]
      linear_combination (gg n t * del n t) * x
    rw [← mul_pow, ← mul_pow, this]
  have e4 : av n t ^ 2 * Bg n t * lagg n t = gg n t ^ 2 * del n t * lgg n t := by
    rw [Bg_form, av_form, show lagg n t = ex t * lgg n t from rfl]
    linear_combination (gg n t ^ 2 * del n t * lgg n t * (ex t * up t + 1)) * x
  have e5 : av n t * lg n t = gg n t * lg5 n t := by
    rw [av_form, lg_form]
    linear_combination (gg n t * lg5 n t) * x
  have e6 : Bg n t * tl n t = del n t * (-dFive n - nuu n t) := by
    rw [tl_form, Bg_form]
    linear_combination (del n t * (-dFive n - nuu n t)) * x
  unfold FHTNum.cF
  rw [e1, e2, e3, e4, e5, e6, lam_split h0, lgg_split h0 h1, nuu_split h0 h1, lg5_split h0 h1]
  unfold cK c4 c5 c6 q3 l2 gg gX
  ring

theorem nu7_split (h0 : 0 < n) (h1 : n < 1) :
    ∀ t, nu7 n t = 2 * dFive n * l2 n t + -2 * intB n * n4 n t + n7 n t := by
  have c := cont7 h0
  refine same_prim (d := fun y => ex y * FHTNum.cF n y) (fun t => prim_deriv
    (ex_cont.mul (cF_po h0 h1).1) t) (fun t => ?_) ?_
  · have g' := gam_der h0 t
    have d' := del_der h0 t
    have m' := muu_der h0 t
    have a' : HasDerivAt (n4 n) _ t := P1_der2 h0 ex_cont c.q3 t
    have b' : HasDerivAt (n7 n) _ t := P1_der2 h0 ex_cont c.cK t
    unfold l2 gX
    refine HasDerivAt.congr_deriv (by dr) ?_
    rw [cF_split h0 h1]
    ring
  · unfold l2 gX n4 n7
    rw [gam_zero, muu_zero, P1_zero, P1_zero, show nu7 n 0 = 0 from intervalIntegral.integral_same]
    ring

/-! ### The integrand of C₇ -/

/-- The numbers in front; j stands for −`dFive`. -/
noncomputable def sb (n : ℝ) : ℝ := 2 * (Real.cos (3 * (Real.pi * n)) * intB n) +
  Real.cos (2 * (Real.pi * n)) * (Kg n * Kg n * Kg n)
noncomputable def sa (n : ℝ) : ℝ := -1 * (Real.cos (5 * (Real.pi * n)) * -dFive n) +
  8 * (Real.cos (4 * (Real.pi * n)) * (intB n * (Kg n * Kg n))) +
  (2 * (Real.cos (3 * (Real.pi * n)) * (Kg n * Kg n * Kg n * (Kg n * Kg n))) +
    4 * (Real.cos (2 * (Real.pi * n)) * (intB n * (Kg n * Kg n))))
noncomputable def sp (n : ℝ) : ℝ := Real.cos (Real.pi * n) * Kg n
noncomputable def scn (n : ℝ) : ℝ := gSeven n + sa n * (Kg n * Kg n) + 8 * (sb n * (intB n * Kg n)) +
  sp n * (8 * (intB n * intB n) + -2 * (Kg n * -dFive n))
noncomputable def o1 (n : ℝ) : ℝ := 4 * (Real.cos (2 * (Real.pi * n)) * (Kg n * -dFive n)) +
  -32 * (Real.cos (Real.pi * n) * (intB n * (Kg n * Kg n * Kg n))) +
  (-4 * (Kg n * Kg n * Kg n * (Kg n * Kg n * Kg n)) + -16 * (intB n * intB n))
noncomputable def o3 (n : ℝ) : ℝ := 32 * (Real.cos (Real.pi * n) * (intB n * Kg n)) +
  8 * (Kg n * Kg n * (Kg n * Kg n))
noncomputable def sl (n : ℝ) : ℝ := -4 * (sb n * (Kg n * Kg n)) +
  (-16 * (sp n * (intB n * Kg n)) + 2 * -dFive n)

/-- The part without words with one or three factors t^n. -/
noncomputable def f7 (n t : ℝ) : ℝ := up t * ((sa n * (gam n t * gam n t) + sl n * l2 n t +
  (sb n * (gam n t * (-8 * L3 n t + 4 * (gam n t * l2 n t))) +
    sp n * (Kg n * Kg n * R4 n t + Kg n * R5 n t + R6 n t))) +
  (2 * intB n * n4 n t + -1 * n7 n t + scn n))

theorem cos_all (x : ℝ) : Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 ∧
    Real.cos (3 * x) = 4 * Real.cos x ^ 3 - 3 * Real.cos x ∧
    Real.cos (4 * x) = 8 * Real.cos x ^ 4 - 8 * Real.cos x ^ 2 + 1 ∧
    Real.cos (5 * x) = 16 * Real.cos x ^ 5 - 20 * Real.cos x ^ 3 + 5 * Real.cos x := by
  have a2 := Real.cos_two_mul x
  have a3 := Real.cos_three_mul x
  have a4 : Real.cos (4 * x) = 8 * Real.cos x ^ 4 - 8 * Real.cos x ^ 2 + 1 := by
    rw [show 4 * x = 2 * (2 * x) by ring, Real.cos_two_mul, a2]
    ring
  refine ⟨a2, a3, a4, ?_⟩
  have p := Real.cos_add (4 * x) x
  have m := Real.cos_sub (4 * x) x
  rw [show 4 * x + x = 5 * x by ring] at p
  rw [show 4 * x - x = 3 * x by ring, a3] at m
  rw [a4] at p m
  linarith

/-- **The integrand of C₇ in the functions at the bang.** -/
theorem seven_form (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) : cSevenDensity n t = f7 n t +
    (o1 n * (Real.cos (3 * (Real.pi * n)) * (up t * gam n t)) +
      o3 n * (Real.cos (2 * (Real.pi * n)) * (up t * L3 n t))) := by
  have x := ex_up t
  have a1 : ex t * av n t ^ 2 = up t * gg n t ^ 2 := by
    rw [av_form]
    linear_combination (up t * gg n t ^ 2) * x
  have a2 : xx n t = up t * (4 * (gg n t ^ 2 * mid n t) + 8 * (gg n t * (intB n - lam n t)) -
      4 * (gg n t ^ 3 * del n t)) := by
    unfold xx
    rw [lead_form h0 h1, Bg_form, av_form]
    linear_combination (up t * (4 * (gg n t ^ 2 * mid n t) + 8 * (gg n t * (intB n - lam n t)) -
      4 * (gg n t ^ 3 * del n t) * (ex t * up t + 1))) * x
  have a3 : yy n t = up t * (8 * (intB n - lam n t) ^ 2 - 24 * ((intB n - lam n t) * gg n t ^ 2 * del n t) +
      16 * ((intB n - lam n t) * gg n t * mid n t) + 10 * (gg n t ^ 4 * del n t ^ 2) -
      8 * (gg n t ^ 3 * del n t * mid n t) - 8 * (gg n t ^ 3 * lgg n t) - gg n t ^ 2 * mTwo n t -
      2 * (gg n t * (-dFive n - nuu n t))) := by
    unfold yy
    rw [lead_form h0 h1, tl_form, Bg_form, show lagg n t = ex t * lgg n t from rfl, av_form]
    linear_combination (up t * (8 * (intB n - lam n t) ^ 2 -
      24 * ((intB n - lam n t) * gg n t ^ 2 * del n t) * (ex t * up t + 1) +
      16 * ((intB n - lam n t) * gg n t * mid n t) +
      10 * (gg n t ^ 4 * del n t ^ 2) * ((ex t * up t) ^ 2 + ex t * up t + 1) -
      8 * (gg n t ^ 3 * del n t * mid n t) * (ex t * up t + 1) -
      8 * (gg n t ^ 3 * lgg n t) * (ex t * up t + 1) - gg n t ^ 2 * mTwo n t -
      2 * (gg n t * (-dFive n - nuu n t)))) * x
  obtain ⟨k2, k3, k4, k5⟩ := cos_all (Real.pi * n)
  rw [seven_phases h0 h1 ht, a1, a2, a3, ts_form, nu7_split h0 h1, mid_form h0, nuu_split h0 h1, mTwo_split h0 h1,
    lgg_split h0 h1, lam_split h0]
  unfold f7 scn sl sa sb sp o1 o3 R6 R5 R4 S4 l2 gg gX
  rw [k2, k3, k4, k5]
  ring

end FHTZeros.B7
