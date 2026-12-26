import FHTZeros.FiveNumber
import FHTZeros.Variation

/-!
# D₅ is a number for every n without a collision

The additional letter is t² (t^n)³, so the expansion at the bang has the same words t^j (t^n)^m,
m ≤ j, as before. The critical exponent is 7n + 4. A word with this exponent has m ≤ 5, and then
(7 − m) n is a whole number (`d_free`). At infinity the integrand grows at most like t^(7n+2)
(`d_far`). So the finite part D₅ exists (`d_five_number`), the second half of `AimFive` says exactly
D₅ ≠ 0 (`d_five_audible`), and `AimFive` is a statement about two numbers (`aim_five_iff`).
-/

namespace FHTZeros
open Set MeasureTheory Filter Topology FHTNum
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

variable {n t : ℝ}

/-! ### At the bang -/

/-- Words with at most d more factors t^n than factors t. -/
abbrev Nr (n : ℝ) (N d : ℕ) (f : ℝ → ℝ) : Prop := Near n N (Cl 0 d) f

theorem Nr.mul (h0 : 0 < n) {N a b : ℕ} {f g : ℝ → ℝ} (hf : Nr n N a f) (hg : Nr n N b g) :
    Nr n N (a + b) fun t => f t * g t := near_mul h0 hf hg

theorem Nr.mul0 (h0 : 0 < n) {N : ℕ} {f g : ℝ → ℝ} (hf : Nr n N 0 f) (hg : Nr n N 0 g) :
    Nr n N 0 fun t => f t * g t := near_mul h0 hf hg

theorem Nr.pow0 (h0 : 0 < n) {N : ℕ} {f : ℝ → ℝ} (hf : Nr n N 0 f) :
    ∀ k : ℕ, Nr n N 0 fun t => f t ^ k
  | 0 => (near_c N 1).congr fun t _ => (pow_zero _).symm
  | k + 1 => ((Nr.pow0 h0 hf k).mul0 h0 hf).congr fun t _ => (pow_succ _ _).symm

theorem Nr.up1 {N : ℕ} {f : ℝ → ℝ} (hf : Nr n N 0 f) : Nr n N 1 f :=
  hf.mono fun _ _ k => ⟨k.1, k.2.trans (Nat.le_succ _)⟩

theorem nr_Tl (h0 : 0 < n) {N : ℕ} {f : ℝ → ℝ} (hp : Po f) (hf : Nr n N 1 f) :
    Nr n N 0 (Tl f) := by
  have a : Nr n N 0 fun t => ∫ s in (0 : ℝ)..t, ex s * f s :=
    near_int h0 (ex_cont.mul hp.1) (near_mul h0 (near_ex h0 N) hf)
  have b := Nr.mul0 h0 (near_up h0 N) ((near_c N (∫ y in Ioi (0 : ℝ), ex y * f y)).add (a.smul h0 (-1)))
  refine Near.congr b fun t _ => ?_
  show up t * _ = up t * _
  ring

theorem nr_Lg (h0 : 0 < n) {N : ℕ} {f : ℝ → ℝ} (hp : Po f) (hf : Nr n N 1 f) :
    Nr n N 0 (Lg f) := by
  have a : Nr n N 0 fun t => ∫ s in (0 : ℝ)..t, up s * f s :=
    near_int h0 (up_cont.mul hp.1) (near_mul h0 (near_up h0 N) hf)
  exact Nr.mul0 h0 (near_ex h0 N) a

theorem nr_qn (N : ℕ) : Nr n N 1 (qn n) ∨ n ≤ 0 := by
  by_cases h0 : 0 < n
  · refine Or.inl ((near_word 1 2 3 ⟨Nat.zero_le _, le_rfl⟩).congr fun t ht => ?_)
    unfold qn
    rw [one_mul, show 3 * n + 2 = ((2 : ℕ) : ℝ) + n * ((3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add_of_nonneg ht (by positivity) (by positivity), Real.rpow_mul ht,
      Real.rpow_natCast, Real.rpow_natCast]
  · exact Or.inr (not_lt.1 h0)

theorem Nr.add {N d : ℕ} {f g : ℝ → ℝ} (hf : Nr n N d f) (hg : Nr n N d g) :
    Nr n N d fun t => f t + g t := Near.add hf hg

theorem Nr.sub (h0 : 0 < n) {N d : ℕ} {f g : ℝ → ℝ} (hf : Nr n N d f) (hg : Nr n N d g) :
    Nr n N d fun t => f t - g t :=
  Near.congr (Near.add hf (Near.smul h0 (-1) hg)) fun t _ => by ring

theorem Nr.neg (h0 : 0 < n) {N d : ℕ} {f : ℝ → ℝ} (hf : Nr n N d f) : Nr n N d fun t => -f t :=
  Near.congr (Near.smul h0 (-1) hf) fun t _ => by ring

/-- Proves `Nr n N 0` for polynomials in functions with this property in the context. -/
macro "nr" h:term : tactic => `(tactic| with_reducible repeat first
  | assumption
  | exact near_c _ _
  | apply Nr.add
  | apply Nr.sub $h
  | apply Nr.neg $h
  | apply Nr.mul0 $h
  | apply Nr.pow0 $h)

/-- All functions of the chain and of its variation. -/
structure AllNr (n : ℝ) (N : ℕ) : Prop where
  x : Nr n N 0 ex
  p : Nr n N 1 fun t => t ^ n
  q : Nr n N 1 (qn n)
  a : Nr n N 0 (av n)
  b : Nr n N 0 (Bg n)
  av : Nr n N 0 (avv n)
  bv : Nr n N 0 (Bgv n)
  m : Nr n N 0 (mid n)
  mv : Nr n N 0 (midv n)
  l : Nr n N 0 (lead n)
  lv : Nr n N 0 (leadv n)
  g : Nr n N 0 (lagg n)
  gv : Nr n N 0 (laggv n)
  tv : Nr n N 0 (tlv n)

theorem all_nr (h0 : 0 < n) (h1 : n < 1) (N : ℕ) : AllNr n N := by
  have x : Nr n N 0 ex := near_ex h0 N
  have p : Nr n N 1 fun t => t ^ n := near_low (near_pn N) (Nat.zero_le _)
  have q : Nr n N 1 (qn n) := (nr_qn N).resolve_right (not_le.2 h0)
  have a : Nr n N 0 (av n) := near_av h0 N
  have b : Nr n N 0 (Bg n) := near_low (near_Bg h0 N) (Nat.zero_le _)
  have a2 : Nr n N 0 (avv n) := nr_Tl h0 (qn_po h0 h1) q
  have b2 : Nr n N 0 (Bgv n) := nr_Lg h0 (qn_po h0 h1) q
  have w : Nr n N 1 (pabv n) := ((q.mul h0 a).mul h0 b |>.add ((p.mul h0 a2).mul h0 b)).add
    ((p.mul h0 a).mul h0 b2)
  have l : Nr n N 0 (lead n) := near_lead h0 h1 N
  have g : Nr n N 0 (lagg n) := near_low (near_lagg h0 h1 N) (Nat.zero_le _)
  have l2 : Nr n N 0 (leadv n) := nr_Tl h0 (pabv_po h0 h1) w
  have g2 : Nr n N 0 (laggv n) := nr_Lg h0 (pabv_po h0 h1) w
  have m : Nr n N 0 (mid n) :=
    near_int h0 ((p_po h0 h1).mul (av_po h0 h1)).1 (p.mul h0 a)
  have m2 : Nr n N 0 (midv n) := near_int h0 (pav_po h0 h1).1 ((p.mul h0 a2).add (q.mul h0 a))
  have c : Nr n N 1 (cThreev n) := by
    refine Nr.add (Nr.mul (b := 0) h0 q (g := fun t => -8 * (av n t * lagg n t) + -8 * (lead n t * Bg n t) +
      4 * (av n t ^ 2 * Bg n t ^ 2)) ?_) (Nr.mul (b := 0) h0 p (g := fun t =>
      -8 * (avv n t * lagg n t + av n t * laggv n t) +
      -8 * (leadv n t * Bg n t + lead n t * Bgv n t) +
      8 * (av n t * avv n t * Bg n t ^ 2 + av n t ^ 2 * Bg n t * Bgv n t)) ?_) <;> nr h0
  exact ⟨x, p, q, a, b, a2, b2, m, m2, l, l2, g, g2, nr_Tl h0 (cThreev_po h0 h1) c⟩

/-- The integrand of D₅ for all real t, in continuous functions. -/
noncomputable def dfive (n t : ℝ) : ℝ :=
    Real.cos (5 * (Real.pi * n)) * (4 * intBv n * (ex t * av n t ^ 2)) +
    Real.cos (4 * (Real.pi * n)) * (4 * Kg n ^ 2 * Kgv n * (ex t * av n t ^ 2)) +
    Real.cos (3 * (Real.pi * n)) * (8 * intB n * (ex t * av n t * avv n t) + Kgv n * xx n t) +
    Real.cos (2 * (Real.pi * n)) * (4 * Kg n ^ 3 * (ex t * av n t * avv n t) +
      2 * Kg n ^ 2 * Kgv n * (ex t * av n t ^ 2)) +
    Real.cos (Real.pi * n) * (Kg n * xxv n t) + -tlv n t

theorem dfive_near (h0 : 0 < n) (h1 : n < 1) (N : ℕ) : Nr n N 0 (dfive n) := by
  obtain ⟨x, p, q, a, b, a2, b2, m, m2, l, l2, g, g2, t2⟩ := all_nr h0 h1 N
  unfold dfive xx xxv
  nr h0

/-- Outside the collisions no word has the critical exponent of D₅. -/
theorem d_free (h0 : 0 < n) (h1 : n < 1) (hF : Free [2, 3, 4, 5, 6, 7] n) {j m : ℕ} (h : Cl 0 0 j m) :
    (j : ℝ) + (m : ℝ) * n ≠ 7 * (n + 1) - 3 := by
  obtain ⟨-, mj⟩ := h
  intro e
  by_cases c : m ≤ 5
  · refine hF (7 - m) (by simp; omega) ((j : ℤ) - 4) ?_
    push_cast [Nat.cast_sub (by omega : m ≤ 7)]
    linarith
  · by_cases d : m = 6
    · rw [d] at e
      push_cast at e
      have a : (4 : ℝ) < (j : ℝ) := by linarith
      have b : (j : ℝ) < (5 : ℝ) := by linarith
      have a' : 4 < j := by exact_mod_cast a
      have b' : j < 5 := by exact_mod_cast b
      omega
    · have k : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 7 ≤ m)
      have k' : (7 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 7 ≤ j)
      have p := mul_le_mul_of_nonneg_right k h0.le
      linarith

/-! ### At infinity -/

/-- At most of the size (1 + t)^(kn + r). -/
def Gw (n : ℝ) (k r : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → |f t| ≤ C * (((1 + t) ^ n) ^ k * (1 + t) ^ r)

theorem Gw.mul {k l r s : ℕ} {f g : ℝ → ℝ} (hf : Gw n k r f) (hg : Gw n l s g) :
    Gw n (k + l) (r + s) fun t => f t * g t := by
  obtain ⟨C, C0, hC⟩ := hf
  obtain ⟨D, D0, hD⟩ := hg
  refine ⟨C * D, mul_nonneg C0 D0, fun t t0 => ?_⟩
  have x : 0 ≤ (1 + t) ^ n := Real.rpow_nonneg (by linarith) n
  have y : 0 ≤ 1 + t := by linarith
  show |f t * g t| ≤ _
  rw [abs_mul]
  refine (mul_le_mul (hC t t0) (hD t t0) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  ring

theorem Gw.add {k r : ℕ} {f g : ℝ → ℝ} (hf : Gw n k r f) (hg : Gw n k r g) :
    Gw n k r fun t => f t + g t := by
  obtain ⟨C, C0, hC⟩ := hf
  obtain ⟨D, D0, hD⟩ := hg
  refine ⟨C + D, add_nonneg C0 D0, fun t t0 => ?_⟩
  show |f t + g t| ≤ _
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hC t t0) (hD t t0))

theorem Gw.smul {k r : ℕ} {f : ℝ → ℝ} (c : ℝ) (hf : Gw n k r f) : Gw n k r fun t => c * f t := by
  obtain ⟨C, C0, hC⟩ := hf
  refine ⟨|c| * C, mul_nonneg (abs_nonneg c) C0, fun t t0 => ?_⟩
  show |c * f t| ≤ _
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC t t0) (abs_nonneg c)

theorem Gr.wide {k : ℕ} {f : ℝ → ℝ} (r : ℕ) (hf : Gr n k f) : Gw n k r f := by
  obtain ⟨C, C0, hC⟩ := hf
  refine ⟨C, C0, fun t t0 => (hC t t0).trans (mul_le_mul_of_nonneg_left ?_ C0)⟩
  have x : 0 ≤ ((1 + t) ^ n) ^ k := pow_nonneg (Real.rpow_nonneg (by linarith) n) k
  exact le_mul_of_one_le_right x (one_le_pow₀ (by linarith))

/-- The part of the growth that is a power of 1 + t can be split off. -/
theorem Gw.Tl (h0 : 0 < n) (h1 : n < 1) {k r : ℕ} {f : ℝ → ℝ} (hp : Po f) (hf : Gw n k r f) :
    Gw n k r (Tl f) := by
  obtain ⟨C, C0, hC⟩ := hf
  have q : Po fun y : ℝ => (1 + y) ^ (k + r) := by
    refine ⟨by fun_prop, 1, k + r, zero_le_one, fun y hy => ?_⟩
    show |(1 + y) ^ (k + r)| ≤ 1 * (1 + y) ^ (k + r)
    rw [one_mul, abs_of_nonneg (pow_nonneg (by linarith) _)]
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ y in Ioi (0 : ℝ), ex y * (1 + y) ^ (k + r) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by
    rw [hM]
    exact setIntegral_nonneg measurableSet_Ioi fun y hy =>
      mul_nonneg (ex_pos y).le (pow_nonneg (by linarith [mem_Ioi.mp hy]) _)
  refine ⟨C * M, mul_nonneg C0 M0, fun t t0 => ?_⟩
  have x : 0 ≤ (1 + t) ^ n := Real.rpow_nonneg (by linarith) n
  have T0 : 0 ≤ 1 + t := by linarith
  have e : FHTZeros.Tl f t = ∫ y in Ioi (0 : ℝ), ex y * f (t + y) := (tail_eq hp t0).symm
  rw [e]
  have b := MeasureTheory.norm_integral_le_of_norm_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun y => ex y * f (t + y))
    (Integrable.const_mul q.integrable (C * (((1 + t) ^ n) ^ k * (1 + t) ^ r)))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => by
      have y0 : 0 < y := mem_Ioi.mp hy
      have o : 1 + (t + y) ≤ (1 + t) * (1 + y) := by nlinarith [mul_nonneg t0 y0.le]
      have a1 : (1 + (t + y)) ^ n ≤ (1 + t) ^ n * (1 + y) := by
        have s1 := Real.rpow_le_rpow (by linarith) o h0.le
        rw [Real.mul_rpow T0 (by linarith)] at s1
        have s3 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + y) h1.le
        rw [Real.rpow_one] at s3
        exact s1.trans (mul_le_mul_of_nonneg_left s3 x)
      have a2 := pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) n) a1 k
      have a3 := pow_le_pow_left₀ (by linarith) o r
      have a4 := mul_le_mul a2 a3 (pow_nonneg (by linarith) _) (by positivity)
      have a5 := (hC (t + y) (by linarith)).trans (mul_le_mul_of_nonneg_left a4 C0)
      show ‖ex y * f (t + y)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ex_pos y)]
      refine (mul_le_mul_of_nonneg_left a5 (ex_pos y).le).trans (le_of_eq ?_)
      rw [mul_pow, mul_pow, pow_add]
      ring))
  rw [Real.norm_eq_abs, integral_const_mul, ← hM] at b
  refine b.trans (le_of_eq ?_)
  ring

theorem Gw.Lg (h0 : 0 < n) {k r : ℕ} {f : ℝ → ℝ} (hf : Gw n k r f) : Gw n k r (Lg f) := by
  obtain ⟨C, C0, hC⟩ := hf
  refine ⟨C, C0, fun t t0 => ?_⟩
  have T0 : 0 ≤ 1 + t := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = C * (((1 + t) ^ n) ^ k * (1 + t) ^ r) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by
    rw [hM]
    have : 0 ≤ (1 + t) ^ n := Real.rpow_nonneg T0 n
    positivity
  rw [← hM]
  have c : Continuous fun y : ℝ => M * Real.exp (2 * y) := by fun_prop
  have b : ‖∫ y in (0 : ℝ)..t, Real.exp (2 * y) * f y‖ ≤ ∫ y in (0 : ℝ)..t, M * Real.exp (2 * y) :=
    intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun y => Real.exp (2 * y) * f y) (g := fun y => M * Real.exp (2 * y)) t0
    (Eventually.of_forall fun y hy => by
      have a1 : (1 + y) ^ n ≤ (1 + t) ^ n :=
        Real.rpow_le_rpow (by linarith [hy.1]) (by linarith [hy.2]) h0.le
      have z : 0 ≤ (1 + y) ^ n := Real.rpow_nonneg (by linarith [hy.1]) n
      have a2 := pow_le_pow_left₀ z a1 k
      have a3 := pow_le_pow_left₀ (by linarith [hy.1]) (by linarith [hy.2] : 1 + y ≤ 1 + t) r
      have a4 := mul_le_mul a2 a3 (pow_nonneg (by linarith [hy.1]) _)
        (pow_nonneg (z.trans a1) k)
      have a5 := (hC y hy.1.le).trans (mul_le_mul_of_nonneg_left a4 C0)
      rw [← hM] at a5
      show ‖Real.exp (2 * y) * f y‖ ≤ M * Real.exp (2 * y)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
      exact mul_le_mul_of_nonneg_left a5 (Real.exp_pos _).le) (c.intervalIntegrable 0 t)
  have v : ∫ y in (0 : ℝ)..t, M * Real.exp (2 * y) =
      M / 2 * Real.exp (2 * t) - M / 2 * Real.exp (2 * 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
    (f := fun s => M / 2 * Real.exp (2 * s)) (f' := fun s => M * Real.exp (2 * s))
    (fun s _ => ((exp_deriv s).const_mul (M / 2)).congr_deriv (by ring)) (c.intervalIntegrable 0 t)
  rw [v, Real.norm_eq_abs] at b
  have p := ex_pos t
  show |ex t * _| ≤ M
  rw [abs_mul, abs_of_pos p]
  refine (mul_le_mul_of_nonneg_left b p.le).trans ?_
  have r : ex t * (M / 2 * Real.exp (2 * t) - M / 2 * Real.exp (2 * 0)) = M / 2 - M / 2 * ex t := by
    rw [mul_zero, Real.exp_zero]
    linear_combination (M / 2) * ex_mul_exp t
  rw [r]
  linarith [mul_nonneg M0 p.le]

theorem gw_qn (h0 : 0 < n) : Gw n 3 2 (qn n) := by
  refine ⟨1, zero_le_one, fun t t0 => ?_⟩
  have T0 : 0 ≤ 1 + t := by linarith
  unfold qn
  rw [abs_of_nonneg (Real.rpow_nonneg t0 _), one_mul]
  refine (Real.rpow_le_rpow t0 (by linarith : t ≤ 1 + t) (by linarith)).trans (le_of_eq ?_)
  rw [show 3 * n + 2 = n * ((3 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_add (by linarith), Real.rpow_mul T0, Real.rpow_natCast, Real.rpow_natCast]

theorem gw_tlv (h0 : 0 < n) (h1 : n < 1) : Gw n 7 2 (tlv n) := by
  have p' := gr_pn (n := n) h0
  have a' : Gr n 1 (av n) := Gr.tail h0 h1 (p_po h0 h1) p'
  have b' : Gr n 1 (Bg n) := Gr.lag h0 p'
  have w' : Gr n 3 (pab n) := (p'.mul a').mul b'
  have l' : Gr n 3 (lead n) := Gr.tail h0 h1 (pab_po h0 h1) w'
  have r' : Gr n 3 (lagg n) := Gr.lag h0 w'
  have p := p'.wide 0
  have a := a'.wide 0
  have b := b'.wide 0
  have l := l'.wide 0
  have g := r'.wide 0
  have q := gw_qn h0
  have a2 : Gw n 3 2 (avv n) := q.Tl h0 h1 (qn_po h0 h1)
  have b2 : Gw n 3 2 (Bgv n) := q.Lg h0
  have w2 : Gw n 5 2 (pabv n) :=
    (((q.mul a).mul b).add ((p.mul a2).mul b)).add ((p.mul a).mul b2)
  have l2 : Gw n 5 2 (leadv n) := w2.Tl h0 h1 (pabv_po h0 h1)
  have g2 : Gw n 5 2 (laggv n) := w2.Lg h0
  have aa : Gw n 2 0 fun t => av n t ^ 2 := by simpa only [pow_two] using a.mul a
  have bb : Gw n 2 0 fun t => Bg n t ^ 2 := by simpa only [pow_two] using b.mul b
  have s1 : Gw n 4 0 fun t => av n t * lagg n t := a.mul g
  have s2 : Gw n 4 0 fun t => lead n t * Bg n t := l.mul b
  have s3 : Gw n 4 0 fun t => av n t ^ 2 * Bg n t ^ 2 := aa.mul bb
  have s : Gw n 4 0 fun t => -8 * (av n t * lagg n t) + -8 * (lead n t * Bg n t) +
      4 * (av n t ^ 2 * Bg n t ^ 2) := ((s1.smul (-8)).add (s2.smul (-8))).add (s3.smul 4)
  have u1 : Gw n 6 2 fun t => avv n t * lagg n t := a2.mul g
  have u2 : Gw n 6 2 fun t => av n t * laggv n t := a.mul g2
  have u3 : Gw n 6 2 fun t => leadv n t * Bg n t := l2.mul b
  have u4 : Gw n 6 2 fun t => lead n t * Bgv n t := l.mul b2
  have u5 : Gw n 6 2 fun t => av n t * avv n t * Bg n t ^ 2 := (a.mul a2).mul bb
  have u6 : Gw n 6 2 fun t => av n t ^ 2 * Bg n t * Bgv n t := (aa.mul b).mul b2
  have u : Gw n 6 2 fun t => -8 * (avv n t * lagg n t + av n t * laggv n t) +
      -8 * (leadv n t * Bg n t + lead n t * Bgv n t) +
      8 * (av n t * avv n t * Bg n t ^ 2 + av n t ^ 2 * Bg n t * Bgv n t) :=
    (((u1.add u2).smul (-8)).add ((u3.add u4).smul (-8))).add ((u5.add u6).smul 8)
  have c1 := q.mul s
  have c2 := p.mul u
  have c : Gw n 7 2 (cThreev n) := Gw.add c1 c2
  exact c.Tl h0 h1 (cThreev_po h0 h1)

/-- The integrand of D₅ without the last function, divided by e^(−2t). -/
noncomputable def dlow (n t : ℝ) : ℝ :=
    Real.cos (5 * (Real.pi * n)) * (4 * intBv n * av n t ^ 2) +
    Real.cos (4 * (Real.pi * n)) * (4 * Kg n ^ 2 * Kgv n * av n t ^ 2) +
    Real.cos (3 * (Real.pi * n)) * (8 * intB n * (av n t * avv n t) + Kgv n *
      (4 * (av n t ^ 2 * mid n t) + 8 * (av n t * lead n t) - 4 * (av n t ^ 3 * Bg n t))) +
    Real.cos (2 * (Real.pi * n)) * (4 * Kg n ^ 3 * (av n t * avv n t) +
      2 * Kg n ^ 2 * Kgv n * av n t ^ 2) +
    Real.cos (Real.pi * n) * (Kg n * (8 * (av n t * avv n t * mid n t) +
      4 * (av n t ^ 2 * midv n t) + 8 * (avv n t * lead n t) + 8 * (av n t * leadv n t) -
      12 * (av n t ^ 2 * avv n t * Bg n t) - 4 * (av n t ^ 3 * Bgv n t)))

theorem dlow_po (h0 : 0 < n) (h1 : n < 1) : Po (dlow n) := by
  have a := av_po h0 h1
  have b := b_po h0 h1
  have a2 := avv_po h0 h1
  have b2 := Bgv_po h0 h1
  have m := mid_po h0 h1
  have m2 := midv_po h0 h1
  have l := lead_po h0 h1
  have l2 := leadv_po h0 h1
  unfold dlow
  po

theorem dfive_low (n t : ℝ) : dfive n t = ex t * dlow n t + -tlv n t := by
  unfold dfive dlow xx xxv
  ring

theorem dfive_cont (h0 : 0 < n) (h1 : n < 1) : Continuous (dfive n) := by
  have e : dfive n = fun t => ex t * dlow n t + -tlv n t := funext (dfive_low n)
  rw [e]
  exact (ex_cont.mul (dlow_po h0 h1).1).add (tlv_po h0 h1).1.neg

/-- (1 + t)^(kn + r) is at most a constant times t^(kn + r) for t ≥ 1. -/
theorem Gw.far (h0 : 0 < n) (h1 : n < 1) {k r : ℕ} {f : ℝ → ℝ} (hf : Gw n k r f) {e : ℝ}
    (he : (k : ℝ) * n + r ≤ e) : ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 1 ≤ t → |f t| ≤ D * t ^ e := by
  obtain ⟨C, C0, hC⟩ := hf
  refine ⟨C * 2 ^ (k + r), by positivity, fun t t1 => ?_⟩
  have t0 : 0 < t := by linarith
  have s1 : (1 + t) ^ n ≤ 2 * t ^ n := by
    have a1 := Real.rpow_le_rpow (by linarith) (by linarith : 1 + t ≤ 2 * t) h0.le
    rw [Real.mul_rpow (by norm_num) t0.le] at a1
    have a2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1.le
    rw [Real.rpow_one] at a2
    exact a1.trans (mul_le_mul_of_nonneg_right a2 (Real.rpow_nonneg t0.le n))
  have s2 := pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) n) s1 k
  have s3 := pow_le_pow_left₀ (by linarith) (by linarith : 1 + t ≤ 2 * t) r
  have p0 : 0 ≤ t ^ n := Real.rpow_nonneg t0.le n
  have s4 := mul_le_mul s2 s3 (by positivity) (by positivity)
  have s5 : (t ^ n) ^ k * t ^ r ≤ t ^ e := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast t r, ← Real.rpow_mul t0.le, ← Real.rpow_add t0]
    exact Real.rpow_le_rpow_of_exponent_le t1 (by linarith)
  refine (hC t t0.le).trans ((mul_le_mul_of_nonneg_left s4 C0).trans ?_)
  have s6 := mul_le_mul_of_nonneg_left s5 (by positivity : 0 ≤ C * 2 ^ (k + r))
  refine le_trans (le_of_eq ?_) s6
  rw [mul_pow, mul_pow, pow_add]
  ring

theorem d_far (h0 : 0 < n) (h1 : n < 1) :
    ∃ D : ℝ, ∀ t : ℝ, 1 ≤ t → |dfive n t| ≤ D * t ^ (7 * (n + 1) - 4) := by
  obtain ⟨B, B0, hB⟩ := po_bdd (dlow_po h0 h1)
  obtain ⟨D, D0, hD⟩ := (gw_tlv h0 h1).far h0 h1 (e := 7 * (n + 1) - 4) (by push_cast; linarith)
  refine ⟨B + D, fun t t1 => ?_⟩
  have o : 1 ≤ t ^ (7 * (n + 1) - 4) := Real.one_le_rpow t1 (by linarith)
  rw [dfive_low, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (hB t (by linarith)).trans (le_mul_of_one_le_right B0 o)
  · rw [abs_neg]
    exact hD t t1

/-! ### The number -/

/-- **D₅ exists for every n between 0 and 1 outside the collisions.** -/
theorem d_five_number (h0 : 0 < n) (h1 : n < 1) (hF : Free [2, 3, 4, 5, 6, 7] n) :
    ∃ v, Fp (7 * (n + 1)) (dFiveDensity n) v := by
  obtain ⟨v, hv⟩ := fp_exists (P := 7 * (n + 1)) h0 (dfive_cont h0 h1) (dfive_near h0 h1 12)
    (by push_cast; linarith) (fun j m h => d_free h0 h1 hF h) (d_far h0 h1)
  exact ⟨v, hv.congr fun r hr => (d_five_phases h0 h1 hr.le).symm⟩

open Classical in
/-- The number D₅, written `dFiveN`; `dFive` in FHT-Numerics is another number. -/
noncomputable def dFiveN (n : ℝ) : ℝ :=
  if h : ∃ v, Fp (7 * (n + 1)) (dFiveDensity n) v then h.choose else 0

theorem dFiveN_spec (h0 : 0 < n) (h1 : n < 1) (hF : Free [2, 3, 4, 5, 6, 7] n) :
    Fp (7 * (n + 1)) (dFiveDensity n) (dFiveN n) := by
  have h := d_five_number h0 h1 hF
  unfold dFiveN
  rw [dite_eq_left h]
  exact h.choose_spec

/-- **The second half of `AimFive` says exactly D₅ ≠ 0.** -/
theorem d_five_audible (h0 : 0 < n) (h1 : n < 1) (hF : Free [2, 3, 4, 5, 6, 7] n) :
    Audible (7 * (n + 1)) (dFiveDensity n) ↔ dFiveN n ≠ 0 := audible_iff (dFiveN_spec h0 h1 hF)

/-- **`AimFive` in two numbers**: where C₅ = 0, 6n and 7n are not whole and D₅ ≠ 0. -/
theorem aim_five_iff : AimFive ↔ ∀ n : ℝ, 0 < n → n < 1 → Free [2, 3, 4, 5] n → cFive n = 0 →
    Free [2, 3, 4, 5, 6, 7] n ∧ dFiveN n ≠ 0 := by
  constructor
  · intro h n h0 h1 hF c
    have hG : Free [2, 3, 5] n := by
      intro q hq
      refine hF q ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      omega
    rcases h n h0 h1 hF with a | ⟨a, b⟩
    · exact absurd c ((five_audible h0 h1 hG).1 a)
    · exact ⟨a, (d_five_audible h0 h1 a).1 b⟩
  · intro h
    refine aim_five_of fun n h0 h1 hF c => ?_
    obtain ⟨a, b⟩ := h n h0 h1 hF c
    exact ⟨a, (d_five_audible h0 h1 a).2 b⟩

end FHTZeros
