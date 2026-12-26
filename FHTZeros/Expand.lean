import FHTZeros.Finite

/-!
# Expansions at the bang, for all n at once

A word (c, j, m) stands for c t^j (t^n)^m. `Near n N S f` says: on [0, 1] the function f is a finite
sum of words with S j m, up to an error ≤ C t^N. Constants, exponentials, t^n, sums, products and
integrals from 0 keep this form, so the whole chain has it. `fp_exists` turns it into a finite part.
-/

namespace FHTZeros
open Set MeasureTheory FHTNum
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

abbrev Word := ℝ × ℕ × ℕ

noncomputable def ev (n : ℝ) : List Word → ℝ → ℝ
  | [], _ => 0
  | w :: L, t => w.1 * (t ^ w.2.1 * (t ^ n) ^ w.2.2) + ev n L t

def Near (n : ℝ) (N : ℕ) (S : ℕ → ℕ → Prop) (f : ℝ → ℝ) : Prop :=
  ∃ L : List Word, (∀ w ∈ L, S w.2.1 w.2.2) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |f t - ev n L t| ≤ C * t ^ N

variable {n : ℝ} {N : ℕ} {S S' S'' : ℕ → ℕ → Prop} {f g : ℝ → ℝ}

theorem ev_append (t : ℝ) : ∀ L M : List Word, ev n (L ++ M) t = ev n L t + ev n M t
  | [], M => (zero_add (ev n M t)).symm
  | w :: L, M => by
      show w.1 * (t ^ w.2.1 * (t ^ n) ^ w.2.2) + ev n (L ++ M) t =
        w.1 * (t ^ w.2.1 * (t ^ n) ^ w.2.2) + ev n L t + ev n M t
      rw [ev_append t L M]
      ring

def wmul (w v : Word) : Word := (w.1 * v.1, w.2.1 + v.2.1, w.2.2 + v.2.2)

def lmul : List Word → List Word → List Word
  | [], _ => []
  | w :: L, M => M.map (wmul w) ++ lmul L M

theorem ev_map (t : ℝ) (w : Word) : ∀ M : List Word,
    ev n (M.map (wmul w)) t = w.1 * (t ^ w.2.1 * (t ^ n) ^ w.2.2) * ev n M t
  | [] => (mul_zero _).symm
  | v :: M => by
      show w.1 * v.1 * (t ^ (w.2.1 + v.2.1) * (t ^ n) ^ (w.2.2 + v.2.2)) +
          ev n (M.map (wmul w)) t = w.1 * (t ^ w.2.1 * (t ^ n) ^ w.2.2) *
            (v.1 * (t ^ v.2.1 * (t ^ n) ^ v.2.2) + ev n M t)
      rw [ev_map t w M, pow_add, pow_add]
      ring

theorem ev_mul (t : ℝ) (M : List Word) : ∀ L : List Word,
    ev n (lmul L M) t = ev n L t * ev n M t
  | [] => (zero_mul _).symm
  | w :: L => by
      show ev n (M.map (wmul w) ++ lmul L M) t =
        (w.1 * (t ^ w.2.1 * (t ^ n) ^ w.2.2) + ev n L t) * ev n M t
      rw [ev_append, ev_map, ev_mul t M L]
      ring

theorem mem_lmul (M : List Word) : ∀ (L : List Word) (x : Word), x ∈ lmul L M →
    ∃ a ∈ L, ∃ b ∈ M, x = wmul a b
  | [], x, h => absurd h List.not_mem_nil
  | w :: L, x, h => by
      rcases List.mem_append.1 h with h | h
      · obtain ⟨b, hb, e⟩ := List.mem_map.1 h
        exact ⟨w, List.mem_cons_self, b, hb, e.symm⟩
      · obtain ⟨a, ha, b, hb, e⟩ := mem_lmul M L x h
        exact ⟨a, List.mem_cons_of_mem w ha, b, hb, e⟩

theorem ev_bound (h0 : 0 < n) : ∀ L : List Word, ∃ B : ℝ, 0 ≤ B ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |ev n L t| ≤ B
  | [] => ⟨0, le_rfl, fun t _ _ => by
      show |(0 : ℝ)| ≤ 0
      rw [abs_zero]⟩
  | w :: L => by
      obtain ⟨B, B0, h⟩ := ev_bound h0 L
      refine ⟨|w.1| + B, add_nonneg (abs_nonneg _) B0, fun t t0 t1 => ?_⟩
      have x0 : 0 ≤ t ^ n := Real.rpow_nonneg t0 n
      have x1 : t ^ n ≤ 1 := Real.rpow_le_one t0 t1 h0.le
      have a : t ^ w.2.1 * (t ^ n) ^ w.2.2 ≤ 1 :=
        (mul_le_of_le_one_left (pow_nonneg x0 _) (pow_le_one₀ t0 t1)).trans (pow_le_one₀ x0 x1)
      have b : 0 ≤ t ^ w.2.1 * (t ^ n) ^ w.2.2 := mul_nonneg (pow_nonneg t0 _) (pow_nonneg x0 _)
      show |w.1 * (t ^ w.2.1 * (t ^ n) ^ w.2.2) + ev n L t| ≤ |w.1| + B
      refine (abs_add_le _ _).trans (add_le_add ?_ (h t t0 t1))
      rw [abs_mul, abs_of_nonneg b]
      exact mul_le_of_le_one_right (abs_nonneg _) a

theorem word_cont (h0 : 0 < n) (c : ℝ) (j m : ℕ) :
    Continuous fun t : ℝ => c * (t ^ j * (t ^ n) ^ m) :=
  continuous_const.mul ((continuous_pow j).mul ((Real.continuous_rpow_const h0.le).pow m))

theorem ev_cont (h0 : 0 < n) : ∀ L : List Word, Continuous (ev n L)
  | [] => continuous_const
  | w :: L => (word_cont h0 w.1 w.2.1 w.2.2).add (ev_cont h0 L)

/-! ### Closure -/

theorem Near.congr (h : Near n N S f) (e : ∀ t, 0 ≤ t → f t = g t) : Near n N S g := by
  obtain ⟨L, hL, C, C0, hC⟩ := h
  refine ⟨L, hL, C, C0, fun t t0 t1 => ?_⟩
  rw [← e t t0]
  exact hC t t0 t1

theorem Near.mono (h : Near n N S f) (e : ∀ j m, S j m → S' j m) : Near n N S' f := by
  obtain ⟨L, hL, r⟩ := h
  exact ⟨L, fun w hw => e _ _ (hL w hw), r⟩

theorem Near.less {M : ℕ} (h : Near n N S f) (l : M ≤ N) : Near n M S f := by
  obtain ⟨L, hL, C, C0, hC⟩ := h
  exact ⟨L, hL, C, C0, fun t t0 t1 => (hC t t0 t1).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one t0 t1 l) C0)⟩

theorem near_word (c : ℝ) (j m : ℕ) (h : S j m) :
    Near n N S fun t => c * (t ^ j * (t ^ n) ^ m) := by
  refine ⟨[(c, j, m)], fun w hw => ?_, 0, le_rfl, fun t t0 t1 => ?_⟩
  · rw [List.mem_singleton.1 hw]
    exact h
  · show |c * (t ^ j * (t ^ n) ^ m) - (c * (t ^ j * (t ^ n) ^ m) + 0)| ≤ 0 * t ^ N
    rw [add_zero, sub_self, abs_zero, zero_mul]

theorem near_const (c : ℝ) (h : S 0 0) : Near n N S fun _ => c :=
  (near_word c 0 0 h).congr fun t _ => by simp

theorem near_x (h : S 0 1) : Near n N S fun t => t ^ n :=
  (near_word 1 0 1 h).congr fun t _ => by simp

theorem Near.add (hf : Near n N S f) (hg : Near n N S g) : Near n N S fun t => f t + g t := by
  obtain ⟨L, hL, C, C0, hC⟩ := hf
  obtain ⟨M, hM, D, D0, hD⟩ := hg
  refine ⟨L ++ M, fun w hw => (List.mem_append.1 hw).elim (hL w) (hM w), C + D, add_nonneg C0 D0,
    fun t t0 t1 => ?_⟩
  show |f t + g t - ev n (L ++ M) t| ≤ (C + D) * t ^ N
  rw [ev_append, show f t + g t - (ev n L t + ev n M t) = f t - ev n L t + (g t - ev n M t) by ring,
    add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hC t t0 t1) (hD t t0 t1))

theorem Near.mul (h0 : 0 < n) (hf : Near n N S f) (hg : Near n N S' g)
    (e : ∀ a b c d, S a b → S' c d → S'' (a + c) (b + d)) : Near n N S'' fun t => f t * g t := by
  obtain ⟨L, hL, C, C0, hC⟩ := hf
  obtain ⟨M, hM, D, D0, hD⟩ := hg
  obtain ⟨A, A0, hA⟩ := ev_bound h0 L
  obtain ⟨B, B0, hB⟩ := ev_bound h0 M
  refine ⟨lmul L M, fun w hw => ?_, C * (D + B) + A * D,
    add_nonneg (mul_nonneg C0 (add_nonneg D0 B0)) (mul_nonneg A0 D0), fun t t0 t1 => ?_⟩
  · obtain ⟨a, ha, b, hb, r⟩ := mem_lmul M L w hw
    rw [r]
    exact e _ _ _ _ (hL a ha) (hM b hb)
  · have p0 : 0 ≤ t ^ N := pow_nonneg t0 N
    have p1 : t ^ N ≤ 1 := pow_le_one₀ t0 t1
    have g1 : |g t| ≤ D + B := by
      have q : |g t| ≤ |g t - ev n M t| + |ev n M t| := by
        have := abs_add_le (g t - ev n M t) (ev n M t)
        rwa [sub_add_cancel] at this
      have r : D * t ^ N ≤ D := mul_le_of_le_one_right D0 p1
      linarith [hD t t0 t1, hB t t0 t1]
    show |f t * g t - ev n (lmul L M) t| ≤ (C * (D + B) + A * D) * t ^ N
    rw [ev_mul, show f t * g t - ev n L t * ev n M t =
      (f t - ev n L t) * g t + ev n L t * (g t - ev n M t) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have m1 := mul_le_mul (hC t t0 t1) g1 (abs_nonneg _) (mul_nonneg C0 p0)
    have m2 := mul_le_mul (hA t t0 t1) (hD t t0 t1) (abs_nonneg _) A0
    refine (add_le_add m1 m2).trans (le_of_eq ?_)
    ring

/-- A constant factor changes no exponent. -/
theorem Near.smul (h0 : 0 < n) (c : ℝ) (hf : Near n N S f) : Near n N S fun t => c * f t :=
  Near.mul (S := fun j m => j = 0 ∧ m = 0) h0 (near_const c ⟨rfl, rfl⟩) hf
    (fun a b c d h k => by
      obtain ⟨rfl, rfl⟩ := h
      rwa [zero_add, zero_add])

/-! ### Integrals from 0 -/

theorem word_int (h0 : 0 < n) (j m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, s ^ j * (s ^ n) ^ m =
      t ^ (j + 1) * (t ^ n) ^ m / ((j : ℝ) + 1 + (m : ℝ) * n) := by
  have jm : 0 ≤ (j : ℝ) + (m : ℝ) * n :=
    add_nonneg (Nat.cast_nonneg j) (mul_nonneg (Nat.cast_nonneg m) h0.le)
  have k : ∀ s : ℝ, 0 < s → ∀ i : ℕ, s ^ i * (s ^ n) ^ m = s ^ ((i : ℝ) + (m : ℝ) * n) := by
    intro s hs i
    rw [Real.rpow_add hs, Real.rpow_natCast, mul_comm (m : ℝ) n, Real.rpow_mul hs.le,
      Real.rpow_natCast]
  rcases ht.eq_or_lt with z | z
  · rw [← z, intervalIntegral.integral_same, zero_pow (by omega : j + 1 ≠ 0), zero_mul, zero_div]
  · have e : ∫ s in (0 : ℝ)..t, s ^ j * (s ^ n) ^ m =
        ∫ s in (0 : ℝ)..t, s ^ ((j : ℝ) + (m : ℝ) * n) := by
      rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs => k s hs.1 j
    have k' := k t z (j + 1)
    rw [Nat.cast_add, Nat.cast_one] at k'
    rw [e, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero, k',
      show (j : ℝ) + (m : ℝ) * n + 1 = (j : ℝ) + 1 + (m : ℝ) * n by ring]

noncomputable def pw (n : ℝ) (w : Word) : Word :=
  (w.1 / ((w.2.1 : ℝ) + 1 + (w.2.2 : ℝ) * n), w.2.1 + 1, w.2.2)

theorem ev_prim (h0 : 0 < n) {t : ℝ} (ht : 0 ≤ t) : ∀ L : List Word,
    ∫ s in (0 : ℝ)..t, ev n L s = ev n (L.map (pw n)) t
  | [] => intervalIntegral.integral_zero
  | w :: L => by
      have a := intervalIntegral.integral_add
        ((word_cont h0 w.1 w.2.1 w.2.2).intervalIntegrable (μ := volume) 0 t)
        ((ev_cont h0 L).intervalIntegrable (μ := volume) 0 t)
      refine (show ∫ s in (0 : ℝ)..t, ev n (w :: L) s =
        ∫ s in (0 : ℝ)..t, (w.1 * (s ^ w.2.1 * (s ^ n) ^ w.2.2) + ev n L s) from rfl).trans (a.trans ?_)
      rw [intervalIntegral.integral_const_mul, word_int h0 _ _ ht, ev_prim h0 ht L]
      show _ = w.1 / ((w.2.1 : ℝ) + 1 + (w.2.2 : ℝ) * n) *
        (t ^ (w.2.1 + 1) * (t ^ n) ^ w.2.2) + ev n (L.map (pw n)) t
      ring

/-- An integral from 0 gains one power of t, also in the error. -/
theorem Near.prim (h0 : 0 < n) (hc : Continuous f) (hf : Near n N S f)
    (e : ∀ j m, S j m → S' (j + 1) m) : Near n (N + 1) S' fun t => ∫ s in (0 : ℝ)..t, f s := by
  obtain ⟨L, hL, C, C0, hC⟩ := hf
  refine ⟨L.map (pw n), fun w hw => ?_, C, C0, fun t t0 t1 => ?_⟩
  · obtain ⟨a, ha, r⟩ := List.mem_map.1 hw
    rw [← r]
    exact e _ _ (hL a ha)
  · have d := intervalIntegral.integral_sub (hc.intervalIntegrable (μ := volume) 0 t)
      ((ev_cont h0 L).intervalIntegrable (μ := volume) 0 t)
    show |(∫ s in (0 : ℝ)..t, f s) - ev n (L.map (pw n)) t| ≤ C * t ^ (N + 1)
    rw [← ev_prim h0 t0, ← d]
    have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (f := fun s => f s - ev n L s) (C := C * t ^ N) (by
        intro s hs
        rw [uIoc_of_le t0] at hs
        rw [Real.norm_eq_abs]
        exact (hC s hs.1.le (hs.2.trans t1)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2 N) C0))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t0] at b
    refine b.trans (le_of_eq ?_)
    rw [pow_succ]
    ring

theorem near_exp (h0 : 0 < n) (c : ℝ) (e : ∀ j, S j 0) :
    ∀ N : ℕ, Near n N S fun t => Real.exp (c * t) := by
  have hc : Continuous fun t : ℝ => Real.exp (c * t) := by fun_prop
  have key : ∀ N : ℕ, Near n N (fun _ m => m = 0) fun t => Real.exp (c * t) := by
    intro N
    induction N with
    | zero =>
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        hc.continuousOn
      refine ⟨[], fun w hw => absurd hw List.not_mem_nil, |C|, abs_nonneg C, fun t t0 t1 => ?_⟩
      show |Real.exp (c * t) - 0| ≤ |C| * t ^ 0
      rw [sub_zero, pow_zero, mul_one]
      exact (hC t ⟨t0, t1⟩).trans (le_abs_self C)
    | succ N ih =>
      have p := Near.prim (S' := fun _ m => m = 0) h0 hc ih (fun j m h => h)
      have q := (near_const (n := n) (N := N + 1) (S := fun _ m => m = 0) 1 rfl).add (p.smul h0 c)
      refine q.congr fun t t0 => ?_
      have d : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun s => Real.exp (c * s)) (c * Real.exp (c * s)) s := by
        intro s _
        have h : HasDerivAt (fun s : ℝ => c * s) c s := by
          simpa using (hasDerivAt_id s).const_mul c
        exact h.exp.congr_deriv (by ring)
      have i := intervalIntegral.integral_eq_sub_of_hasDerivAt d
        ((continuous_const.mul hc).intervalIntegrable 0 t)
      rw [intervalIntegral.integral_const_mul, mul_zero, Real.exp_zero] at i
      show 1 + c * ∫ s in (0 : ℝ)..t, Real.exp (c * s) = Real.exp (c * t)
      rw [i]
      ring
  intro N
  refine (key N).mono fun j m h => ?_
  have h' : m = 0 := h
  rw [h']
  exact e j

/-! ### From the expansion to the finite part -/

theorem fp_words {P : ℝ} (h0 : 0 < n) : ∀ L : List Word,
    (∀ w ∈ L, (w.2.1 : ℝ) + (w.2.2 : ℝ) * n ≠ P - 3) →
    ∃ v, Fp P (fun t => if t ≤ 1 then ev n L t else 0) v
  | [], _ => by
      refine ⟨_, fp_good (P := P) (f := fun t => if t ≤ 1 then ev n [] t else 0) ?_⟩
      refine good_congr (f := fun _ => 0) (fun r _ => ?_) ?_
      · show (0 : ℝ) = if r ≤ 1 then 0 else 0
        rw [ite_self]
      · unfold Good
        simp
  | w :: L, h => by
      obtain ⟨v, hv⟩ := fp_words h0 L fun x hx => h x (List.mem_cons_of_mem w hx)
      have c := (fp_cut (P := P) one_pos (h w List.mem_cons_self)).smul w.1
      refine ⟨_, (c.add hv).congr fun r hr => ?_⟩
      show w.1 * (if r ≤ 1 then r ^ ((w.2.1 : ℝ) + (w.2.2 : ℝ) * n) else 0) +
          (if r ≤ 1 then ev n L r else 0) =
        if r ≤ 1 then w.1 * (r ^ w.2.1 * (r ^ n) ^ w.2.2) + ev n L r else 0
      by_cases l : r ≤ 1
      · rw [ite_eq_left l, ite_eq_left l, ite_eq_left l, Real.rpow_add hr, Real.rpow_natCast,
          mul_comm (w.2.2 : ℝ) n, Real.rpow_mul hr.le, Real.rpow_natCast]
      · rw [ite_eq_right l, ite_eq_right l, ite_eq_right l, mul_zero, add_zero]

/-- **An expansion at 0 without the critical power, and a bound at ∞, give a finite part.** -/
theorem fp_exists {P : ℝ} (h0 : 0 < n) (hc : Continuous f) (hN : Near n N S f)
    (hP : P < (N : ℝ) + 3) (hS : ∀ j m : ℕ, S j m → (j : ℝ) + (m : ℝ) * n ≠ P - 3)
    (hi : ∃ D : ℝ, ∀ t : ℝ, 1 ≤ t → |f t| ≤ D * t ^ (P - 4)) : ∃ v, Fp P f v := by
  obtain ⟨L, hL, C, C0, hC⟩ := hN
  obtain ⟨D, hD⟩ := hi
  obtain ⟨v, hv⟩ := fp_words (P := P) h0 L fun w hw => hS _ _ (hL w hw)
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, q = fun t => f t - if t ≤ 1 then ev n L t else 0 := ⟨_, rfl⟩
  have mq : Measurable q := by
    rw [hq]
    exact hc.measurable.sub (Measurable.ite measurableSet_Iic (ev_cont h0 L).measurable
      measurable_const)
  have mw : Measurable fun r : ℝ => r ^ 2 * (r ^ (-P) * q r) :=
    (measurable_id.pow_const 2).mul ((measurable_id.pow_const (-P)).mul mq)
  have g1 : IntegrableOn (fun r : ℝ => r ^ 2 * (r ^ (-P) * q r)) (Ioc 0 1) := by
    have i0 : IntegrableOn (fun r : ℝ => r ^ ((N : ℝ) + 2 - P)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine Integrable.mono' (Integrable.const_mul i0 C) mw.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun r hr => ?_)
    show ‖r ^ 2 * (r ^ (-P) * q r)‖ ≤ C * r ^ ((N : ℝ) + 2 - P)
    have b := hC r hr.1.le hr.2
    have qr : q r = f r - ev n L r := by
      rw [hq]
      show f r - (if r ≤ 1 then ev n L r else 0) = _
      rw [ite_eq_left hr.2]
    have w0 : 0 ≤ r ^ 2 * r ^ (-P) := mul_nonneg (sq_nonneg r) (Real.rpow_nonneg hr.1.le _)
    have p : r ^ ((N : ℝ) + 2 - P) = r ^ 2 * r ^ (-P) * r ^ N := by
      rw [show (N : ℝ) + 2 - P = 2 + (-P + (N : ℝ)) by ring, Real.rpow_add hr.1,
        Real.rpow_add hr.1, Real.rpow_two, Real.rpow_natCast]
      ring
    rw [Real.norm_eq_abs, ← mul_assoc, abs_mul, abs_of_nonneg w0, qr, p]
    refine (mul_le_mul_of_nonneg_left b w0).trans (le_of_eq ?_)
    ring
  have g2 : IntegrableOn (fun r : ℝ => r ^ 2 * (r ^ (-P) * q r)) (Ioi 1) := by
    have i0 : IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    refine Integrable.mono' (Integrable.const_mul i0 D) mw.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
    show ‖r ^ 2 * (r ^ (-P) * q r)‖ ≤ D * r ^ (-2 : ℝ)
    have r1 : 1 < r := mem_Ioi.mp hr
    have r0 : 0 < r := one_pos.trans r1
    have b := hD r r1.le
    have qr : q r = f r := by
      rw [hq]
      show f r - (if r ≤ 1 then ev n L r else 0) = _
      rw [ite_eq_right (not_le.2 r1), sub_zero]
    have w0 : 0 ≤ r ^ 2 * r ^ (-P) := mul_nonneg (sq_nonneg r) (Real.rpow_nonneg r0.le _)
    have p : r ^ (-2 : ℝ) = r ^ 2 * r ^ (-P) * r ^ (P - 4) := by
      rw [show (-2 : ℝ) = 2 + (-P + (P - 4)) by ring, Real.rpow_add r0, Real.rpow_add r0,
        Real.rpow_two]
      ring
    rw [Real.norm_eq_abs, ← mul_assoc, abs_mul, abs_of_nonneg w0, qr, p]
    refine (mul_le_mul_of_nonneg_left b w0).trans (le_of_eq ?_)
    ring
  have gq : Good P q := by
    have u := g1.union g2
    rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at u
    exact u
  refine ⟨_, (hv.add (fp_good gq)).congr fun r _ => ?_⟩
  rw [hq]
  show (if r ≤ 1 then ev n L r else 0) + (f r - if r ≤ 1 then ev n L r else 0) = f r
  ring

end FHTZeros
