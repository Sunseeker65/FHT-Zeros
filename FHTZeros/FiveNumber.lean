import FHTZeros.Phases
import FHTZeros.Expand

/-!
# C₅ is a number for every n

Near the bang everything is written with E = e^(2t), G = K − ∫₀^t e^(−2y) y^n dy and
δ = ∫₀^t e^(2y) y^n dy. Then the integrand of C₅ is

  E (cos 3πn · 4 I₁ G² + cos 2πn · 2 K³ G² + cos πn · 4 K G (G (γδ − μ) + 2 (I₁ − λ)) − (J − ν))

(`five_form`). Its expansion contains no word with the critical exponent 5n + 2, if 2n, 3n and 5n are
no whole numbers. The words with exactly one factor t^n carry the factor cos 2πn, and this factor is
zero at n = 1/4 and n = 3/4 (`five_near`). At infinity the integrand grows at most like t^(5n)
(`five_far`). So the finite part C₅ exists (`five_number`), and the first half of `AimFive` says
exactly that this number is not zero (`five_audible`). At n = 1/4 and 3/4 the number on the axis is
not C₅ itself, see `Free`; therefore `AimFive` leaves out these two values.
-/

namespace FHTZeros
open Set MeasureTheory Filter Topology FHTNum
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

variable {n t : ℝ}

/-! ### The functions at the bang -/

noncomputable def up (t : ℝ) : ℝ := Real.exp (2 * t)
/-- γ = ∫₀^t e^(−2y) y^n. -/
noncomputable def gam (n t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, ex y * y ^ n
/-- δ = ∫₀^t e^(2y) y^n. -/
noncomputable def del (n t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, up y * y ^ n
/-- G = K − γ. -/
noncomputable def gg (n t : ℝ) : ℝ := Kg n - gam n t
/-- μ = ∫₀^t δ' γ. -/
noncomputable def muu (n t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, up y * y ^ n * gam n y
/-- λ = ∫₀^t γ' G δ. -/
noncomputable def lam (n t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, ex y * y ^ n * (gg n y * del n y)
/-- ν = ∫₀^t e^(−2y) `cThree`. -/
noncomputable def nuu (n t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, ex y * cThree n y

theorem up_cont : Continuous up := by
  unfold up
  fun_prop

theorem ex_up (t : ℝ) : ex t * up t = 1 := ex_mul_exp t

theorem pn_cont (h0 : 0 < n) : Continuous fun y : ℝ => y ^ n := Real.continuous_rpow_const h0.le

theorem gam_cont (h0 : 0 < n) : Continuous (gam n) := prim_cont (ex_cont.mul (pn_cont h0))
theorem del_cont (h0 : 0 < n) : Continuous (del n) := prim_cont (up_cont.mul (pn_cont h0))
theorem gg_cont (h0 : 0 < n) : Continuous (gg n) := continuous_const.sub (gam_cont h0)

theorem av_form (n t : ℝ) : av n t = up t * gg n t := rfl

theorem Bg_form (n t : ℝ) : Bg n t = ex t * del n t := rfl

theorem mid_form (h0 : 0 < n) (t : ℝ) : mid n t = Kg n * del n t - muu n t := by
  have c1 : Continuous fun y => Kg n * (up y * y ^ n) :=
    continuous_const.mul (up_cont.mul (pn_cont h0))
  have c2 : Continuous fun y => up y * y ^ n * gam n y :=
    (up_cont.mul (pn_cont h0)).mul (gam_cont h0)
  have d := intervalIntegral.integral_sub (c1.intervalIntegrable (μ := volume) 0 t)
    (c2.intervalIntegrable (μ := volume) 0 t)
  have e : mid n t = ∫ y in (0 : ℝ)..t, (Kg n * (up y * y ^ n) - up y * y ^ n * gam n y) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    show y ^ n * (up y * (Kg n - gam n y)) = Kg n * (up y * y ^ n) - up y * y ^ n * gam n y
    ring
  rw [e]
  refine d.trans ?_
  rw [intervalIntegral.integral_const_mul]
  rfl

theorem lead_form (h0 : 0 < n) (h1 : n < 1) (t : ℝ) : lead n t = up t * (intB n - lam n t) := by
  have e : ∫ y in (0 : ℝ)..t, ex y * pab n y = lam n t := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    show ex y * (y ^ n * (up y * gg n y) * (ex y * del n y)) = ex y * y ^ n * (gg n y * del n y)
    linear_combination (ex y * y ^ n * gg n y * del n y) * ex_up y
  unfold lead
  rw [e, ← intB_eq h0 h1]
  rfl

theorem tl_form (n t : ℝ) : tl n t = up t * (-dFive n - nuu n t) := by
  unfold tl dFive nuu up
  rw [neg_neg]

/-- **The integrand of C₅ in the functions at the bang.** -/
theorem five_form (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) : cFiveDensity n t = up t *
    (Real.cos (3 * (Real.pi * n)) * (4 * intB n * gg n t ^ 2) +
      Real.cos (2 * (Real.pi * n)) * (2 * Kg n ^ 3 * gg n t ^ 2) +
      Real.cos (Real.pi * n) * (4 * Kg n * (gg n t * (gg n t * (gam n t * del n t - muu n t) +
        2 * (intB n - lam n t)))) + (dFive n + nuu n t)) := by
  have x := ex_up t
  have q1 : ex t * (up t * gg n t) ^ 2 = up t * gg n t ^ 2 := by
    linear_combination (up t * gg n t ^ 2) * x
  have q2 : ex t * (up t * gg n t) * (up t * (intB n - lam n t)) =
      up t * (gg n t * (intB n - lam n t)) := by
    linear_combination (up t * gg n t * (intB n - lam n t)) * x
  have q3 : ex t * (up t * gg n t) ^ 3 * (ex t * del n t) = up t * (gg n t ^ 3 * del n t) := by
    linear_combination (up t * gg n t ^ 3 * del n t * (ex t * up t + 1)) * x
  have g : gam n t = Kg n - gg n t := by
    unfold gg
    ring
  rw [five_phases h0 h1 ht]
  unfold fThree fTwo fOne fZero
  rw [tl_form, lead_form h0 h1, mid_form h0, Bg_form, av_form, q1, q2, q3, g]
  ring

/-! ### Which words occur -/

/-- At least k factors t^n, and at most d more of them than factors t. -/
def Cl (k d : ℕ) (j m : ℕ) : Prop := k ≤ m ∧ m ≤ j + d

theorem Cl.mul {a b c d j m i l : ℕ} (h : Cl a b j m) (k : Cl c d i l) :
    Cl (a + c) (b + d) (j + i) (m + l) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨k1, k2⟩ := k
  constructor <;> omega

theorem Cl.prim {a d j m : ℕ} (h : Cl a (d + 1) j m) : Cl a d (j + 1) m := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> omega

theorem near_ex (h0 : 0 < n) (N : ℕ) : Near n N (Cl 0 0) ex :=
  (near_exp h0 (-2) (fun j => ⟨le_rfl, Nat.zero_le _⟩) N).congr fun t _ => by
    unfold ex
    congr 1
    ring

theorem near_up (h0 : 0 < n) (N : ℕ) : Near n N (Cl 0 0) up :=
  near_exp h0 2 (fun j => ⟨le_rfl, Nat.zero_le _⟩) N

theorem near_pn (N : ℕ) : Near n N (Cl 1 1) fun t => t ^ n :=
  near_x ⟨le_rfl, le_rfl⟩

theorem near_c (N : ℕ) (c : ℝ) : Near n N (Cl 0 0) fun _ => c := near_const c ⟨le_rfl, le_rfl⟩

theorem near_mul (h0 : 0 < n) {N a b c d : ℕ} {f g : ℝ → ℝ} (hf : Near n N (Cl a b) f)
    (hg : Near n N (Cl c d) g) : Near n N (Cl (a + c) (b + d)) fun t => f t * g t :=
  hf.mul h0 hg fun _ _ _ _ h k => h.mul k

theorem near_low {N a b c : ℕ} {f : ℝ → ℝ} (hf : Near n N (Cl a b) f) (h : c ≤ a) :
    Near n N (Cl c b) f := hf.mono fun _ _ k => ⟨h.trans k.1, k.2⟩

theorem near_int (h0 : 0 < n) {N a d : ℕ} {f : ℝ → ℝ} (hc : Continuous f)
    (hf : Near n N (Cl a (d + 1)) f) : Near n N (Cl a d) fun t => ∫ s in (0 : ℝ)..t, f s :=
  (hf.prim h0 hc fun _ _ k => k.prim).less (Nat.le_succ N)

theorem near_gam (h0 : 0 < n) (N : ℕ) : Near n N (Cl 1 0) (gam n) := by
  have h : Near n N (Cl (0 + 1) (0 + 1)) fun t => ex t * t ^ n :=
    near_mul h0 (near_ex h0 N) (near_pn N)
  exact near_int h0 (ex_cont.mul (pn_cont h0)) (near_low h le_rfl)

theorem near_upn (h0 : 0 < n) (N : ℕ) : Near n N (Cl 1 1) fun t => up t * t ^ n := by
  have h : Near n N (Cl (0 + 1) (0 + 1)) fun t => up t * t ^ n :=
    near_mul h0 (near_up h0 N) (near_pn N)
  exact near_low h le_rfl

theorem near_exn (h0 : 0 < n) (N : ℕ) : Near n N (Cl 1 1) fun t => ex t * t ^ n := by
  have h : Near n N (Cl (0 + 1) (0 + 1)) fun t => ex t * t ^ n :=
    near_mul h0 (near_ex h0 N) (near_pn N)
  exact near_low h le_rfl

theorem near_del (h0 : 0 < n) (N : ℕ) : Near n N (Cl 1 0) (del n) :=
  near_int h0 (up_cont.mul (pn_cont h0)) (near_upn h0 N)

theorem near_gg (h0 : 0 < n) (N : ℕ) : Near n N (Cl 0 0) (gg n) :=
  ((near_c N (Kg n)).add ((near_low (near_gam h0 N) (Nat.zero_le 1)).smul h0 (-1))).congr
    fun t _ => by
      unfold gg
      ring

theorem near_muu (h0 : 0 < n) (N : ℕ) : Near n N (Cl 2 0) (muu n) := by
  have h : Near n N (Cl (1 + 1) (1 + 0)) fun t => up t * t ^ n * gam n t :=
    near_mul h0 (near_upn h0 N) (near_gam h0 N)
  exact near_int h0 ((up_cont.mul (pn_cont h0)).mul (gam_cont h0)) (near_low h le_rfl)

theorem near_lam (h0 : 0 < n) (N : ℕ) : Near n N (Cl 2 0) (lam n) := by
  have g : Near n N (Cl (0 + 1) (0 + 0)) fun t => gg n t * del n t :=
    near_mul h0 (near_gg h0 N) (near_del h0 N)
  have h : Near n N (Cl (1 + (0 + 1)) (1 + (0 + 0))) fun t => ex t * t ^ n * (gg n t * del n t) :=
    near_mul h0 (near_exn h0 N) g
  exact near_int h0 ((ex_cont.mul (pn_cont h0)).mul ((gg_cont h0).mul (del_cont h0)))
    (near_low h le_rfl)

theorem near_av (h0 : 0 < n) (N : ℕ) : Near n N (Cl 0 0) (av n) := by
  have h : Near n N (Cl (0 + 0) (0 + 0)) fun t => up t * gg n t :=
    near_mul h0 (near_up h0 N) (near_gg h0 N)
  exact h

theorem near_Bg (h0 : 0 < n) (N : ℕ) : Near n N (Cl 1 0) (Bg n) := by
  have h : Near n N (Cl (0 + 1) (0 + 0)) fun t => ex t * del n t :=
    near_mul h0 (near_ex h0 N) (near_del h0 N)
  exact near_low h le_rfl

theorem near_lead (h0 : 0 < n) (h1 : n < 1) (N : ℕ) : Near n N (Cl 0 0) (lead n) := by
  have g : Near n N (Cl 0 0) fun t => intB n + -1 * lam n t :=
    (near_c N (intB n)).add ((near_low (near_lam h0 N) (Nat.zero_le 2)).smul h0 (-1))
  have h : Near n N (Cl (0 + 0) (0 + 0)) fun t => up t * (intB n + -1 * lam n t) :=
    near_mul h0 (near_up h0 N) g
  refine Near.congr h fun t _ => ?_
  rw [lead_form h0 h1]
  ring

theorem near_pab (h0 : 0 < n) (N : ℕ) : Near n N (Cl 2 1) (pab n) := by
  have g : Near n N (Cl (1 + 0) (1 + 0)) fun t => t ^ n * av n t :=
    near_mul h0 (near_pn N) (near_av h0 N)
  have h : Near n N (Cl (1 + 0 + 1) (1 + 0 + 0)) fun t => t ^ n * av n t * Bg n t :=
    near_mul h0 g (near_Bg h0 N)
  exact near_low h le_rfl

theorem near_lagg (h0 : 0 < n) (h1 : n < 1) (N : ℕ) : Near n N (Cl 2 0) (lagg n) := by
  have g : Near n N (Cl (0 + 2) (0 + 1)) fun t => up t * pab n t :=
    near_mul h0 (near_up h0 N) (near_pab h0 N)
  have i : Near n N (Cl 2 0) fun t => ∫ s in (0 : ℝ)..t, up s * pab n s :=
    near_int h0 (up_cont.mul (pab_po h0 h1).1) (near_low g le_rfl)
  have h : Near n N (Cl (0 + 2) (0 + 0)) fun t => ex t * ∫ s in (0 : ℝ)..t, up s * pab n s :=
    near_mul h0 (near_ex h0 N) i
  exact near_low h le_rfl

theorem near_cThree (h0 : 0 < n) (h1 : n < 1) (N : ℕ) : Near n N (Cl 2 1) (cThree n) := by
  have a := near_av h0 N
  have b := near_Bg h0 N
  have s1 : Near n N (Cl (0 + 2) (0 + 0)) fun t => av n t * lagg n t :=
    near_mul h0 a (near_lagg h0 h1 N)
  have s2 : Near n N (Cl (0 + 1) (0 + 0)) fun t => lead n t * Bg n t :=
    near_mul h0 (near_lead h0 h1 N) b
  have s3 : Near n N (Cl (0 + 0 + (1 + 1)) (0 + 0 + (0 + 0))) fun t =>
      av n t * av n t * (Bg n t * Bg n t) := near_mul h0 (near_mul h0 a a) (near_mul h0 b b)
  have r1 : Near n N (Cl 1 0) fun t => av n t * lagg n t := near_low s1 (by norm_num)
  have r2 : Near n N (Cl 1 0) fun t => lead n t * Bg n t := near_low s2 (by norm_num)
  have r3 : Near n N (Cl 1 0) fun t => av n t * av n t * (Bg n t * Bg n t) :=
    near_low s3 (by norm_num)
  have s : Near n N (Cl 1 0) fun t => -8 * (av n t * lagg n t) + -8 * (lead n t * Bg n t) +
      4 * (av n t * av n t * (Bg n t * Bg n t)) :=
    ((r1.smul h0 (-8)).add (r2.smul h0 (-8))).add (r3.smul h0 4)
  have h : Near n N (Cl (1 + 1) (1 + 0)) fun t => t ^ n * (-8 * (av n t * lagg n t) +
      -8 * (lead n t * Bg n t) + 4 * (av n t * av n t * (Bg n t * Bg n t))) :=
    near_mul h0 (near_pn N) s
  exact near_low h le_rfl

theorem near_nuu (h0 : 0 < n) (h1 : n < 1) (N : ℕ) : Near n N (Cl 2 0) (nuu n) := by
  have h : Near n N (Cl (0 + 2) (0 + 1)) fun t => ex t * cThree n t :=
    near_mul h0 (near_ex h0 N) (near_cThree h0 h1 N)
  exact near_int h0 (ex_cont.mul (cThree_po h0 h1).1) (near_low h le_rfl)

/-! ### The words with one factor t^n -/

/-- No word with exactly one factor t^n. -/
def Sk (j m : ℕ) : Prop := m ≠ 1 ∧ m ≤ j

/-- The factor of the words with exactly one factor t^n. -/
noncomputable def one5 (n : ℝ) : ℝ :=
  Real.cos (2 * (Real.pi * n)) * (16 * Kg n * intB n * Real.cos (Real.pi * n) + 4 * Kg n ^ 4)

theorem cos_three (x : ℝ) :
    Real.cos (3 * x) + Real.cos x = 2 * (Real.cos (2 * x) * Real.cos x) := by
  have a := Real.cos_add (2 * x) x
  have b := Real.cos_sub (2 * x) x
  rw [show 2 * x + x = 3 * x by ring] at a
  rw [show 2 * x - x = x by ring] at b
  linarith

/-- Without −`one5` · E γ the integrand of C₅ has no word with exactly one factor t^n. -/
theorem five_skip (h0 : 0 < n) (h1 : n < 1) (N : ℕ) :
    Near n N Sk fun t => cFiveDensity n t + one5 n * (up t * gam n t) := by
  have a := near_gam (n := n) h0 N
  have b := near_del (n := n) h0 N
  have m := near_muu (n := n) h0 N
  have l := near_lam (n := n) h0 N
  have g := near_gg (n := n) h0 N
  have u := near_up (n := n) h0 N
  have ab : Near n N (Cl 2 0) fun t => gam n t * del n t := near_mul h0 a b
  have aa : Near n N (Cl 2 0) fun t => gam n t * gam n t := near_mul h0 a a
  have w1 : Near n N (Cl 2 0) fun t => gam n t * del n t + -1 * muu n t := ab.add (m.smul h0 (-1))
  have w2 : Near n N (Cl (0 + 2) (0 + 0)) fun t => gg n t * (gam n t * del n t + -1 * muu n t) :=
    near_mul h0 g w1
  have w3 : Near n N (Cl 2 0) fun t => gg n t * (gam n t * del n t + -1 * muu n t) :=
    near_low w2 le_rfl
  have w4 : Near n N (Cl 2 0) fun t =>
      gg n t * (gam n t * del n t + -1 * muu n t) + -2 * lam n t := w3.add (l.smul h0 (-2))
  have w5 : Near n N (Cl (0 + 2) (0 + 0)) fun t =>
      gg n t * (gg n t * (gam n t * del n t + -1 * muu n t) + -2 * lam n t) := near_mul h0 g w4
  have w6 : Near n N (Cl 2 0) fun t =>
      gg n t * (gg n t * (gam n t * del n t + -1 * muu n t) + -2 * lam n t) := near_low w5 le_rfl
  obtain ⟨p, hp⟩ : ∃ p, p = Real.cos (3 * (Real.pi * n)) * (4 * intB n) +
    Real.cos (2 * (Real.pi * n)) * (2 * Kg n ^ 3) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Real.cos (Real.pi * n) * (4 * Kg n) := ⟨_, rfl⟩
  have s : Near n N (Cl 2 0) fun t => p * (gam n t * gam n t) +
      q * (gg n t * (gg n t * (gam n t * del n t + -1 * muu n t) + -2 * lam n t)) + nuu n t :=
    ((aa.smul h0 p).add (w6.smul h0 q)).add (near_nuu h0 h1 N)
  have us : Near n N (Cl (0 + 2) (0 + 0)) fun t => up t * (p * (gam n t * gam n t) +
      q * (gg n t * (gg n t * (gam n t * del n t + -1 * muu n t) + -2 * lam n t)) + nuu n t) :=
    near_mul h0 u s
  have us' : Near n N Sk fun t => up t * (p * (gam n t * gam n t) +
      q * (gg n t * (gg n t * (gam n t * del n t + -1 * muu n t) + -2 * lam n t)) + nuu n t) := by
    refine us.mono fun j m k => ?_
    obtain ⟨k1, k2⟩ := k
    constructor <;> omega
  have u' : Near n N Sk up := near_exp h0 2 (fun j => ⟨by norm_num, Nat.zero_le _⟩) N
  have z := (u'.smul h0 (p * Kg n ^ 2 + q * (2 * Kg n * intB n) + dFive n)).add us'
  refine z.congr fun t ht => ?_
  have c := cos_three (Real.pi * n)
  have hg : gg n t = Kg n - gam n t := rfl
  try beta_reduce
  rw [five_form h0 h1 ht, hp, hq]
  unfold one5
  rw [hg]
  linear_combination (8 * Kg n * intB n * (up t * gam n t)) * c

/-- If 2n is no whole number but 4n is one, then cos 2πn = 0. -/
theorem cos_quarter (h0 : 0 < n) (h1 : n < 1) (h2 : ∀ z : ℤ, 2 * n ≠ (z : ℝ)) {z : ℤ}
    (hz : 4 * n = (z : ℝ)) : Real.cos (2 * (Real.pi * n)) = 0 := by
  have l : (0 : ℝ) < (z : ℝ) := by linarith
  have r : (z : ℝ) < (4 : ℤ) := by
    push_cast
    linarith
  have l' : 0 < z := by exact_mod_cast l
  have r' : z < 4 := by exact_mod_cast r
  have k : z = 1 ∨ z = 2 ∨ z = 3 := by omega
  rcases k with k | k | k
  · rw [k, Int.cast_one] at hz
    rw [show 2 * (Real.pi * n) = Real.pi / 2 by linear_combination (Real.pi / 2) * hz]
    exact Real.cos_pi_div_two
  · refine absurd ?_ (h2 1)
    rw [k] at hz
    push_cast at hz ⊢
    linarith
  · rw [k] at hz
    push_cast at hz
    rw [show 2 * (Real.pi * n) = Real.pi / 2 + Real.pi by linear_combination (Real.pi / 2) * hz,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]

/-- Outside the collisions no word of `Sk` has the critical exponent. -/
theorem skip_free (h0 : 0 < n) (h1 : n < 1) (hF : Free [2, 3, 5] n) {j m : ℕ} (h : Sk j m) :
    (j : ℝ) + (m : ℝ) * n ≠ 5 * (n + 1) - 3 := by
  obtain ⟨m1, mj⟩ := h
  have f2 := hF 2 (by simp)
  have f3 := hF 3 (by simp)
  have f5 := hF 5 (by simp)
  intro e
  have c : m = 0 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ 5 ≤ m := by omega
  rcases c with c | c | c | c | c
  · rw [c] at e
    refine f5 ((j : ℤ) - 2) ?_
    push_cast at e ⊢
    linarith
  · rw [c] at e
    refine f3 ((j : ℤ) - 2) ?_
    push_cast at e ⊢
    linarith
  · rw [c] at e
    refine f2 ((j : ℤ) - 2) ?_
    push_cast at e ⊢
    linarith
  · rw [c] at e
    push_cast at e
    have k : (4 : ℝ) ≤ (j : ℝ) := by
      rw [c] at mj
      exact_mod_cast mj
    linarith
  · have k : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast c
    have k' : (5 : ℝ) ≤ (j : ℝ) := by exact_mod_cast c.trans mj
    have p := mul_nonneg (sub_nonneg.2 k) h0.le
    linarith

/-- **The integrand of C₅ has no word with the critical exponent.** -/
theorem five_near (h0 : 0 < n) (h1 : n < 1) (hF : Free [2, 3, 5] n) (N : ℕ) :
    Near n N (fun j m => (j : ℝ) + (m : ℝ) * n ≠ 5 * (n + 1) - 3) (cFiveDensity n) := by
  have s := (five_skip h0 h1 N).mono (S' := fun j m => (j : ℝ) + (m : ℝ) * n ≠ 5 * (n + 1) - 3)
    fun j m h => skip_free h0 h1 hF h
  have f2 := hF 2 (by simp)
  by_cases w : ∃ z : ℤ, 4 * n = (z : ℝ)
  · obtain ⟨z, hz⟩ := w
    have c := cos_quarter h0 h1 (fun z e => f2 z (by push_cast; exact e)) hz
    refine s.congr fun t _ => ?_
    unfold one5
    rw [c]
    ring
  · have e1 : Near n N (Cl 0 0) fun t => up t * gam n t := by
      have h : Near n N (Cl (0 + 1) (0 + 0)) fun t => up t * gam n t :=
        near_mul h0 (near_up h0 N) (near_gam h0 N)
      exact near_low h (Nat.zero_le _)
    have e2 : Near n N (fun j m => (j : ℝ) + (m : ℝ) * n ≠ 5 * (n + 1) - 3) fun t =>
        up t * gam n t := by
      refine e1.mono fun j m h => ?_
      by_cases m1 : m = 1
      · intro e
        rw [m1] at e
        refine w ⟨(j : ℤ) - 2, ?_⟩
        push_cast at e ⊢
        linarith
      · refine skip_free h0 h1 hF ⟨m1, ?_⟩
        have := h.2
        omega
    refine (s.add (e2.smul h0 (-one5 n))).congr fun t _ => ?_
    ring

/-! ### At infinity -/

/-- At most of the size (1 + t)^(kn). -/
def Gr (n : ℝ) (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → |f t| ≤ C * ((1 + t) ^ n) ^ k

theorem Gr.mul {k l : ℕ} {f g : ℝ → ℝ} (hf : Gr n k f) (hg : Gr n l g) :
    Gr n (k + l) fun t => f t * g t := by
  obtain ⟨C, C0, hC⟩ := hf
  obtain ⟨D, D0, hD⟩ := hg
  refine ⟨C * D, mul_nonneg C0 D0, fun t t0 => ?_⟩
  have x : 0 ≤ (1 + t) ^ n := Real.rpow_nonneg (by linarith) n
  show |f t * g t| ≤ C * D * ((1 + t) ^ n) ^ (k + l)
  rw [abs_mul, pow_add]
  refine (mul_le_mul (hC t t0) (hD t t0) (abs_nonneg _)
    (mul_nonneg C0 (pow_nonneg x k))).trans (le_of_eq ?_)
  ring

theorem Gr.add {k : ℕ} {f g : ℝ → ℝ} (hf : Gr n k f) (hg : Gr n k g) :
    Gr n k fun t => f t + g t := by
  obtain ⟨C, C0, hC⟩ := hf
  obtain ⟨D, D0, hD⟩ := hg
  refine ⟨C + D, add_nonneg C0 D0, fun t t0 => ?_⟩
  show |f t + g t| ≤ (C + D) * ((1 + t) ^ n) ^ k
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hC t t0) (hD t t0))

theorem Gr.smul {k : ℕ} {f : ℝ → ℝ} (c : ℝ) (hf : Gr n k f) : Gr n k fun t => c * f t := by
  obtain ⟨C, C0, hC⟩ := hf
  refine ⟨|c| * C, mul_nonneg (abs_nonneg c) C0, fun t t0 => ?_⟩
  show |c * f t| ≤ |c| * C * ((1 + t) ^ n) ^ k
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC t t0) (abs_nonneg c)

theorem gr_pn (h0 : 0 < n) : Gr n 1 fun t => t ^ n := by
  refine ⟨1, zero_le_one, fun t t0 => ?_⟩
  show |t ^ n| ≤ 1 * ((1 + t) ^ n) ^ 1
  rw [abs_of_nonneg (Real.rpow_nonneg t0 n), one_mul, pow_one]
  exact Real.rpow_le_rpow t0 (by linarith) h0.le

/-- e^(2t) ∫_t^∞ e^(−2y) f keeps the size. -/
theorem Gr.tail {k : ℕ} {f : ℝ → ℝ} (h0 : 0 < n) (h1 : n < 1) (hp : Po f) (hf : Gr n k f) :
    Gr n k fun t => Real.exp (2 * t) *
      ((∫ y in Ioi (0 : ℝ), ex y * f y) - ∫ y in (0 : ℝ)..t, ex y * f y) := by
  obtain ⟨C, C0, hC⟩ := hf
  have q : Po fun y : ℝ => (1 + y) ^ k := by
    refine ⟨by fun_prop, 1, k, zero_le_one, fun y hy => ?_⟩
    show |(1 + y) ^ k| ≤ 1 * (1 + y) ^ k
    rw [one_mul, abs_of_nonneg (pow_nonneg (by linarith) k)]
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ y in Ioi (0 : ℝ), ex y * (1 + y) ^ k := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by
    rw [hM]
    refine setIntegral_nonneg measurableSet_Ioi fun y hy => ?_
    have y0 : 0 < y := mem_Ioi.mp hy
    exact mul_nonneg (ex_pos y).le (pow_nonneg (by linarith) k)
  refine ⟨C * M, mul_nonneg C0 M0, fun t t0 => ?_⟩
  have x : 0 ≤ (1 + t) ^ n := Real.rpow_nonneg (by linarith) n
  show |Real.exp (2 * t) * ((∫ y in Ioi (0 : ℝ), ex y * f y) - ∫ y in (0 : ℝ)..t, ex y * f y)| ≤
    C * M * ((1 + t) ^ n) ^ k
  rw [← tail_eq hp t0]
  have i : IntegrableOn (fun y => C * ((1 + t) ^ n) ^ k * (ex y * (1 + y) ^ k)) (Ioi 0) :=
    Integrable.const_mul q.integrable _
  have b : ‖∫ y in Ioi (0 : ℝ), ex y * f (t + y)‖ ≤
      ∫ y in Ioi (0 : ℝ), C * ((1 + t) ^ n) ^ k * (ex y * (1 + y) ^ k) :=
    MeasureTheory.norm_integral_le_of_norm_le i
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => by
      have y0 : 0 < y := mem_Ioi.mp hy
      have a1 : (1 + (t + y)) ^ n ≤ (1 + t) ^ n * (1 + y) := by
        have s1 : (1 + (t + y)) ^ n ≤ ((1 + t) * (1 + y)) ^ n :=
          Real.rpow_le_rpow (by linarith) (by linarith [mul_nonneg t0 y0.le]) h0.le
        have s2 : ((1 + t) * (1 + y)) ^ n = (1 + t) ^ n * (1 + y) ^ n :=
          Real.mul_rpow (by linarith) (by linarith)
        have s3 : (1 + y) ^ n ≤ (1 + y) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) h1.le
        rw [Real.rpow_one] at s3
        rw [s2] at s1
        exact s1.trans (mul_le_mul_of_nonneg_left s3 x)
      have z : 0 ≤ (1 + (t + y)) ^ n := Real.rpow_nonneg (by linarith) n
      have a2 := pow_le_pow_left₀ z a1 k
      rw [mul_pow] at a2
      have a3 := (hC (t + y) (by linarith)).trans (mul_le_mul_of_nonneg_left a2 C0)
      show ‖ex y * f (t + y)‖ ≤ C * ((1 + t) ^ n) ^ k * (ex y * (1 + y) ^ k)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ex_pos y)]
      refine (mul_le_mul_of_nonneg_left a3 (ex_pos y).le).trans (le_of_eq ?_)
      ring))
  rw [Real.norm_eq_abs, integral_const_mul, ← hM] at b
  refine b.trans (le_of_eq ?_)
  ring

/-- e^(−2t) ∫₀^t e^(2y) f keeps the size. -/
theorem Gr.lag {k : ℕ} {f : ℝ → ℝ} (h0 : 0 < n) (hf : Gr n k f) :
    Gr n k fun t => ex t * ∫ y in (0 : ℝ)..t, Real.exp (2 * y) * f y := by
  obtain ⟨C, C0, hC⟩ := hf
  refine ⟨C, C0, fun t t0 => ?_⟩
  have x : 0 ≤ (1 + t) ^ n := Real.rpow_nonneg (by linarith) n
  have M0 : 0 ≤ C * ((1 + t) ^ n) ^ k := mul_nonneg C0 (pow_nonneg x k)
  show |ex t * ∫ y in (0 : ℝ)..t, Real.exp (2 * y) * f y| ≤ C * ((1 + t) ^ n) ^ k
  generalize hM : C * ((1 + t) ^ n) ^ k = M at M0 ⊢
  have c : Continuous fun y : ℝ => M * Real.exp (2 * y) := by fun_prop
  have b : ‖∫ y in (0 : ℝ)..t, Real.exp (2 * y) * f y‖ ≤ ∫ y in (0 : ℝ)..t, M * Real.exp (2 * y) :=
    intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun y => Real.exp (2 * y) * f y) (g := fun y => M * Real.exp (2 * y)) t0
    (Eventually.of_forall fun y hy => by
      have a1 : (1 + y) ^ n ≤ (1 + t) ^ n :=
        Real.rpow_le_rpow (by linarith [hy.1]) (by linarith [hy.2]) h0.le
      have z : 0 ≤ (1 + y) ^ n := Real.rpow_nonneg (by linarith [hy.1]) n
      have a2 := (hC y hy.1.le).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z a1 k) C0)
      rw [hM] at a2
      show ‖Real.exp (2 * y) * f y‖ ≤ M * Real.exp (2 * y)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
      exact mul_le_mul_of_nonneg_left a2 (Real.exp_pos _).le) (c.intervalIntegrable 0 t)
  have v : ∫ y in (0 : ℝ)..t, M * Real.exp (2 * y) =
      M / 2 * Real.exp (2 * t) - M / 2 * Real.exp (2 * 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
    (f := fun s => M / 2 * Real.exp (2 * s)) (f' := fun s => M * Real.exp (2 * s))
    (fun s _ => ((exp_deriv s).const_mul (M / 2)).congr_deriv (by ring)) (c.intervalIntegrable 0 t)
  rw [v, Real.norm_eq_abs] at b
  have e := ex_mul_exp t
  have p := ex_pos t
  rw [abs_mul, abs_of_pos p]
  refine (mul_le_mul_of_nonneg_left b p.le).trans ?_
  have r : ex t * (M / 2 * Real.exp (2 * t) - M / 2 * Real.exp (2 * 0)) =
      M / 2 - M / 2 * ex t := by
    rw [mul_zero, Real.exp_zero]
    linear_combination (M / 2) * e
  rw [r]
  have := mul_nonneg M0 p.le
  linarith

theorem gr_tl (h0 : 0 < n) (h1 : n < 1) : Gr n 5 (tl n) := by
  have p := gr_pn (n := n) h0
  have a : Gr n 1 (av n) := Gr.tail h0 h1 (p_po h0 h1) p
  have b : Gr n 1 (Bg n) := Gr.lag h0 p
  have w : Gr n 3 (pab n) := (p.mul a).mul b
  have l : Gr n 3 (lead n) := Gr.tail h0 h1 (pab_po h0 h1) w
  have r : Gr n 3 (lagg n) := Gr.lag h0 w
  have s1 : Gr n 4 fun t => av n t * lagg n t := a.mul r
  have s2 : Gr n 4 fun t => lead n t * Bg n t := l.mul b
  have s3 : Gr n 4 fun t => av n t * av n t * (Bg n t * Bg n t) := (a.mul a).mul (b.mul b)
  have s : Gr n 4 fun t => -8 * (av n t * lagg n t) + -8 * (lead n t * Bg n t) +
      4 * (av n t * av n t * (Bg n t * Bg n t)) :=
    ((s1.smul (-8)).add (s2.smul (-8))).add (s3.smul 4)
  have c : Gr n (1 + 4) (cThree n) := p.mul s
  exact Gr.tail h0 h1 (cThree_po h0 h1) c

theorem po_bdd {f : ℝ → ℝ} (hf : Po f) : ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 ≤ t → |ex t * f t| ≤ D := by
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hf.tendsto 1 one_pos
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (ex_cont.mul hf.1).continuousOn
  refine ⟨|C| + 1, by positivity, fun t t0 => ?_⟩
  rcases le_total t T with h | h
  · have b : |ex t * f t| ≤ C := hC t ⟨t0, h⟩
    linarith [le_abs_self C]
  · have b := hT t h
    rw [Real.dist_eq, sub_zero] at b
    linarith [abs_nonneg C]

/-- The integrand of C₅ for all real t, in continuous functions. -/
noncomputable def five (n t : ℝ) : ℝ := ex t *
  (Real.cos (3 * (Real.pi * n)) * (4 * intB n * av n t ^ 2) +
  Real.cos (2 * (Real.pi * n)) * (2 * Kg n ^ 3 * av n t ^ 2) +
  Real.cos (Real.pi * n) * (Kg n * (4 * (av n t ^ 2 * mid n t) + 8 * (av n t * lead n t) -
    4 * (av n t ^ 3 * Bg n t)))) + -1 * tl n t

theorem five_eq (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) : cFiveDensity n t = five n t := by
  rw [five_phases h0 h1 ht]
  unfold fThree fTwo fOne fZero five
  ring

theorem five_po (h0 : 0 < n) (h1 : n < 1) :
    Po fun t => Real.cos (3 * (Real.pi * n)) * (4 * intB n * av n t ^ 2) +
      Real.cos (2 * (Real.pi * n)) * (2 * Kg n ^ 3 * av n t ^ 2) +
      Real.cos (Real.pi * n) * (Kg n * (4 * (av n t ^ 2 * mid n t) + 8 * (av n t * lead n t) -
        4 * (av n t ^ 3 * Bg n t))) := by
  have a := av_po h0 h1
  have b := b_po h0 h1
  have m := mid_po h0 h1
  have l := lead_po h0 h1
  po

theorem five_cont (h0 : 0 < n) (h1 : n < 1) : Continuous (five n) :=
  (ex_cont.mul (five_po h0 h1).1).add (continuous_const.mul (cThree_po h0 h1).tail.1)

/-- For t ≥ 1 the integrand is at most of the size t^(5n+1). -/
theorem five_far (h0 : 0 < n) (h1 : n < 1) :
    ∃ D : ℝ, ∀ t : ℝ, 1 ≤ t → |five n t| ≤ D * t ^ (5 * (n + 1) - 4) := by
  obtain ⟨C, C0, hC⟩ := gr_tl h0 h1
  obtain ⟨B, B0, hB⟩ := po_bdd (five_po h0 h1)
  refine ⟨B + C * 32, fun t t1 => ?_⟩
  have t0 : 0 < t := one_pos.trans_le t1
  have x0 : 0 ≤ t ^ n := Real.rpow_nonneg t0.le n
  have s1 : (1 + t) ^ n ≤ 2 * t ^ n := by
    have a1 : (1 + t) ^ n ≤ (2 * t) ^ n := Real.rpow_le_rpow (by linarith) (by linarith) h0.le
    have a2 : (2 * t) ^ n = (2 : ℝ) ^ n * t ^ n := Real.mul_rpow zero_le_two t0.le
    have a3 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two h1.le
    rw [Real.rpow_one] at a3
    rw [a2] at a1
    exact a1.trans (mul_le_mul_of_nonneg_right a3 x0)
  have s2 : ((1 + t) ^ n) ^ 5 ≤ 32 * (t ^ n) ^ 5 := by
    refine (pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) n) s1 5).trans (le_of_eq ?_)
    ring
  have e : t ^ (5 * (n + 1) - 4) = (t ^ n) ^ 5 * t := by
    rw [show 5 * (n + 1) - 4 = n * ((5 : ℕ) : ℝ) + 1 by push_cast; ring, Real.rpow_add t0,
      Real.rpow_mul t0.le, Real.rpow_natCast, Real.rpow_one]
  have y1 : 1 ≤ (t ^ n) ^ 5 := one_le_pow₀ (Real.one_le_rpow t1 h0.le)
  have y0 : 0 ≤ (t ^ n) ^ 5 := zero_le_one.trans y1
  have z : (t ^ n) ^ 5 ≤ (t ^ n) ^ 5 * t := le_mul_of_one_le_right y0 t1
  have b2 := (hC t t0.le).trans (mul_le_mul_of_nonneg_left s2 C0)
  have c1 := mul_le_mul_of_nonneg_left (y1.trans z) B0
  have c2 := mul_le_mul_of_nonneg_left z (mul_nonneg C0 (by norm_num : (0 : ℝ) ≤ 32))
  rw [e]
  unfold five
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (-1 : ℝ), abs_neg, abs_one, one_mul]
  refine (add_le_add (hB t t0.le) b2).trans ?_
  linarith

/-! ### The number -/

/-- **C₅ exists for every n between 0 and 1 outside the collisions.** -/
theorem five_number (h0 : 0 < n) (h1 : n < 1) (hF : Free [2, 3, 5] n) :
    ∃ v, Fp (5 * (n + 1)) (cFiveDensity n) v := by
  have a := (five_near h0 h1 hF 8).congr fun t ht => five_eq h0 h1 ht
  obtain ⟨v, hv⟩ := fp_exists (P := 5 * (n + 1)) h0 (five_cont h0 h1) a
    (by push_cast; linarith) (fun j m h => h) (five_far h0 h1)
  exact ⟨v, hv.congr fun r hr => (five_eq h0 h1 hr.le).symm⟩

open Classical in
/-- The number C₅. -/
noncomputable def cFive (n : ℝ) : ℝ :=
  if h : ∃ v, Fp (5 * (n + 1)) (cFiveDensity n) v then h.choose else 0

theorem cFive_spec (h0 : 0 < n) (h1 : n < 1) (hF : Free [2, 3, 5] n) :
    Fp (5 * (n + 1)) (cFiveDensity n) (cFive n) := by
  have h := five_number h0 h1 hF
  unfold cFive
  rw [dite_eq_left h]
  exact h.choose_spec

/-- **The first half of `AimFive` says exactly C₅ ≠ 0.** -/
theorem five_audible (h0 : 0 < n) (h1 : n < 1) (hF : Free [2, 3, 5] n) :
    Audible (5 * (n + 1)) (cFiveDensity n) ↔ cFive n ≠ 0 := audible_iff (cFive_spec h0 h1 hF)

/-- Outside the zeros of C₅ nothing more is needed. -/
theorem aim_five_of (h : ∀ n : ℝ, 0 < n → n < 1 → Free [2, 3, 4, 5] n → cFive n = 0 →
    Free [2, 3, 4, 5, 6, 7] n ∧ Audible (7 * (n + 1)) (dFiveDensity n)) : AimFive := by
  intro n h0 h1 hF
  by_cases c : cFive n = 0
  · exact Or.inr (h n h0 h1 hF c)
  · have hG : Free [2, 3, 5] n := by
      intro q hq
      refine hF q ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      omega
    exact Or.inl ((five_audible h0 h1 hG).2 c)

end FHTZeros
