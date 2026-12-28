import FHTZeros.Program

/-!
# The scalars of the program are correct

`Sc.Is v s a`: the program number s encloses the real number a at the place v of the interval.
-/

namespace FHTZeros.TM
set_option linter.unusedVariables false

variable {v : ℝ}

theorem d_pos : (0 : ℝ) < (dD : ℝ) := by unfold dD; norm_num

/-- A scalar in terms of its first word. -/
theorem Row.Has.w0 {r : Row} {a : ℝ} (h : r.Has 0 v (fun a => |a|) 1 a) :
    |a - ev4 v r.w0| ≤ r.e := by
  have q := h.h
  have l := h.ok.l
  unfold Row.w0
  cases hF : r.F with
  | nil =>
    rw [hF] at q
    simpa [eL, ev4, V4.z] using q
  | cons w l =>
    rw [hF] at q
    simpa [eL] using q

theorem Sc.Is.w0 {s : Sc} {a : ℝ} (h : s.Is v a) (g : s.g = true) :
    |(dD : ℝ) * a - ev4 v s.r.w0| ≤ s.r.e := (h g).w0

theorem Sc.is_of {w : V4} {e : ℕ} {a : ℝ} (h : |(dD : ℝ) * a - ev4 v w| ≤ e) :
    (Sc.of w e).Is v a := fun _ => has_one h

theorem Sc.is_int (k : ℤ) : (Sc.int k).Is v (k : ℝ) := by
  refine Sc.is_of (le_of_eq ?_)
  simp [ev4]
  ring

theorem Sc.Is.congr {s : Sc} {a b : ℝ} (h : s.Is v a) (e : a = b) : s.Is v b := e ▸ h

/-- Rounding down in the four coefficients costs at most 4. -/
theorem fd_err (hv : |v| ≤ 1) (w : V4) {k : ℤ} (hk : 0 < k) :
    |ev4 v w / k - ev4 v (w.fd k)| ≤ 4 := by
  have k0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have c : ∀ a : ℤ, |(a : ℝ) / k - ((a / k : ℤ) : ℝ)| ≤ 1 := by
    intro a
    have h1 := Int.emod_nonneg a hk.ne'
    have h2 := Int.emod_lt_of_pos a hk
    have h3 := Int.emod_add_mul_ediv a k
    have e : (a : ℝ) / k - ((a / k : ℤ) : ℝ) = ((a % k : ℤ) : ℝ) / k := by
      have h4 : (a : ℝ) = ((a % k : ℤ) : ℝ) + k * ((a / k : ℤ) : ℝ) := by exact_mod_cast h3.symm
      rw [h4]
      field_simp
      simp
    rw [e, abs_of_nonneg (div_nonneg (by exact_mod_cast h1) k0.le), div_le_one k0]
    exact_mod_cast h2.le
  have m : ∀ (x y b : ℝ), |x| ≤ 1 → |y| ≤ b → |x + v * y| ≤ 1 + b := by
    intro x y b hx hy
    have h1 : |v * y| ≤ b := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans hy
    exact (abs_add_le _ _).trans (add_le_add hx h1)
  have e : ev4 v w / k - ev4 v (w.fd k) = ((w.a : ℝ) / k - ((w.a / k : ℤ) : ℝ)) +
      v * (((w.b : ℝ) / k - ((w.b / k : ℤ) : ℝ)) + v * (((w.c : ℝ) / k - ((w.c / k : ℤ) : ℝ)) +
        v * ((w.d : ℝ) / k - ((w.d / k : ℤ) : ℝ)))) := by
    unfold ev4 V4.fd
    ring
  rw [e]
  refine (m _ _ _ (c _) (m _ _ _ (c _) (m _ _ _ (c _) (c _)))).trans ?_
  norm_num

theorem Sc.Is.dvn (hv : |v| ≤ 1) {s : Sc} {a : ℝ} (k : ℕ) (h : s.Is v a) :
    (s.dvn k).Is v (a / k) := fun g => by
  have g' : s.g = true ∧ 0 < k := by simpa [Sc.dvn, Nat.blt_eq] using g
  have q := h.w0 g'.1
  have k0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast g'.2
  have r := fd_err hv s.r.w0 (k := (k : ℤ)) (by exact_mod_cast g'.2)
  refine has_one ?_
  rw [Int.cast_natCast] at r
  have e : (dD : ℝ) * (a / k) - ev4 v (s.r.w0.fd k) =
      ((dD : ℝ) * a - ev4 v s.r.w0) / k + (ev4 v s.r.w0 / k - ev4 v (s.r.w0.fd k)) := by
    field_simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (b := (s.r.e : ℝ) / k) (d := 4) ?_ r).trans ?_)
  · rw [abs_div, abs_of_pos k0]
    exact div_le_div_of_nonneg_right q k0.le
  · have t : (s.r.e : ℝ) / k ≤ ((s.r.e / k : ℕ) : ℝ) + 1 := by
      have := Nat.lt_div_mul_add (a := s.r.e) g'.2
      rw [div_le_iff₀ k0]
      have h2 : (s.r.e : ℝ) < ((s.r.e / k * k + k : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h2 ⊢
      linarith
    push_cast
    linarith

/-- Not zero: checked on 17 pieces of the interval. -/
theorem Sc.Is.ne (hv : |v| ≤ 1) {s : Sc} {a : ℝ} (h : s.Is v a) (g : s.ne = true) : a ≠ 0 := by
  have g' : s.g = true ∧ s.r.w0.big s.r.e 17 = true := by simpa [Sc.ne] using g
  have q := h.w0 g'.1
  obtain ⟨w, hw⟩ : ∃ w, w = s.r.w0 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = s.r.e := ⟨_, rfl⟩
  have b := g'.2
  rw [← hw, ← he] at b q
  have big : ∀ m : ℕ, w.big e m = true → ∀ k < m,
      512 * e + 32 * (w.b.natAbs + 2 * w.c.natAbs + 3 * w.d.natAbs) < (w.at8 ((k : ℤ) - 8)).natAbs := by
    intro m
    induction m with
    | zero => intro _ k hk; omega
    | succ m ih =>
      intro hm k hk
      simp only [V4.big, Bool.and_eq_true, Nat.blt_eq] at hm
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with l | l
      · exact ih hm.2 k l
      · rw [l]
        exact hm.1
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  obtain ⟨i, i1, i2⟩ : ∃ i : ℤ, |v - (i : ℝ) / 8| ≤ 1 / 16 ∧ (-8 ≤ i ∧ i ≤ 8) := by
    refine ⟨round (8 * v), ?_, ?_, ?_⟩
    · have := abs_sub_round (8 * v)
      rw [show v - (round (8 * v) : ℝ) / 8 = (8 * v - round (8 * v)) / 8 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
    · have := abs_le.1 (abs_sub_round (8 * v))
      have h : (-9 : ℝ) < (round (8 * v) : ℝ) := by linarith [this.2]
      have : (-9 : ℤ) < round (8 * v) := by exact_mod_cast h
      omega
    · have := abs_le.1 (abs_sub_round (8 * v))
      have h : (round (8 * v) : ℝ) < 9 := by linarith [this.1]
      have : round (8 * v) < (9 : ℤ) := by exact_mod_cast h
      omega
  have c := big 17 b (i + 8).toNat (by omega)
  rw [show (((i + 8).toNat : ℕ) : ℤ) - 8 = i by omega] at c
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (i : ℝ) / 8 := ⟨_, rfl⟩
  have t1 : |t| ≤ 1 := by
    rw [ht, abs_le]
    have h1 : (-8 : ℝ) ≤ (i : ℝ) := by exact_mod_cast i2.1
    have h2 : (i : ℝ) ≤ 8 := by exact_mod_cast i2.2
    constructor <;> linarith
  rw [← ht] at i1
  have at8 : ((w.at8 i : ℤ) : ℝ) = 512 * ev4 t w := by
    unfold V4.at8 ev4
    rw [ht]
    push_cast
    ring
  have c' : (512 : ℝ) * e + 32 * (|(w.b : ℝ)| + 2 * |(w.c : ℝ)| + 3 * |(w.d : ℝ)|) < 512 * |ev4 t w| := by
    have : ((512 * e + 32 * (w.b.natAbs + 2 * w.c.natAbs + 3 * w.d.natAbs) : ℕ) : ℝ) <
        (((w.at8 i).natAbs : ℕ) : ℝ) := by exact_mod_cast c
    rw [Nat.cast_natAbs, Int.cast_abs, at8, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 512)] at this
    push_cast [Nat.cast_natAbs] at this
    exact this
  have dif : |ev4 v w - ev4 t w| ≤ 1 / 16 * (|(w.b : ℝ)| + 2 * |(w.c : ℝ)| + 3 * |(w.d : ℝ)|) := by
    have e1 : ev4 v w - ev4 t w = (v - t) * (w.b + (v + t) * w.c + (v * v + v * t + t * t) * w.d) := by
      unfold ev4
      ring
    rw [e1, abs_mul]
    have m1 : |v + t| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    have k : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → |x * y| ≤ 1 := fun x y hx hy => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy
    have m2 : |v * v + v * t + t * t| ≤ 3 := by
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      linarith [k v v hv hv, k v t hv t1, k t t t1 t1]
    refine mul_le_mul i1 ?_ (abs_nonneg _) (by norm_num)
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right m1 (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right m2 (abs_nonneg _)
  intro a0
  rw [a0, mul_zero, zero_sub, abs_neg] at q
  have tri : |ev4 t w| ≤ |ev4 v w| + |ev4 v w - ev4 t w| := by
    have := abs_sub_abs_le_abs_sub (ev4 t w) (ev4 v w)
    rw [abs_sub_comm (ev4 t w)] at this
    linarith
  linarith

/-- Multiplication by ν. -/
theorem Sc.Is.nu (hv : |v| ≤ 1) {s : Sc} {a : ℝ} (h : s.Is v a) (pole : Bool) :
    (s.nu pole).Is v (if pole then v * a else a) := by
  cases pole with
  | false => simpa [Sc.nu] using h
  | true =>
    intro g
    have g' : s.g = true := by simpa [Sc.nu] using g
    have q := h.w0 g'
    simp only [Sc.nu, ite_true]
    refine has_one ?_
    have e : (dD : ℝ) * (v * a) - ev4 v ⟨0, s.r.w0.a, s.r.w0.b, s.r.w0.c⟩ =
        v * ((dD : ℝ) * a - ev4 v s.r.w0) + v * v * v * v * s.r.w0.d := by
      unfold ev4
      push_cast
      ring
    rw [e]
    have p4 : |v * v * v * v| ≤ 1 := by
      have : |v * v * v * v| = |v| ^ 4 := by
        simp only [abs_mul]
        ring
      rw [this]
      exact pow_le_one₀ (abs_nonneg _) hv
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (v * v * v * v)]
    push_cast [Nat.cast_natAbs]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hv).trans q)
      (mul_le_of_le_one_left (abs_nonneg _) p4)

/-! ### Cosines -/

/-- n is the place v of the interval p. -/
def Pl.At (p : Pl) (n v : ℝ) : Prop := (p.R : ℝ) * n = p.N0 + p.W * v

theorem fl1 (a : ℤ) {k : ℤ} (hk : 0 < k) : |(a : ℝ) / k - ((a / k : ℤ) : ℝ)| ≤ 1 := by
  have k0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 := Int.emod_nonneg a hk.ne'
  have h2 := Int.emod_lt_of_pos a hk
  have h3 := Int.emod_add_mul_ediv a k
  have e : (a : ℝ) / k - ((a / k : ℤ) : ℝ) = ((a % k : ℤ) : ℝ) / k := by
    have h4 : (a : ℝ) = ((a % k : ℤ) : ℝ) + k * ((a / k : ℤ) : ℝ) := by exact_mod_cast h3.symm
    rw [h4]
    field_simp
    simp
  rw [e, abs_of_nonneg (div_nonneg (by exact_mod_cast h1) k0.le), div_le_one k0]
  exact_mod_cast h2.le

theorem pi_near : |Real.pi - (piN : ℝ) / 100000000000000000000| ≤ 1 / 100000000000000000000 := by
  have a := Real.pi_gt_d20
  have b := Real.pi_lt_d20
  unfold piN
  rw [abs_le]
  constructor <;> push_cast <;> linarith

theorem x4_is {p : Pl} {n : ℝ} (hv : |v| ≤ 1) (hp : p.At n v) (hR : 0 < p.R) (h0 : 0 < n)
    (h1 : n < 1) : p.x4.Is v (Real.pi * n / 4) := by
  have R0 : (0 : ℝ) < (p.R : ℝ) := by exact_mod_cast hR
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = 4 * p.R * 100000000000000000000 := ⟨_, rfl⟩
  have k0 : 0 < k := by
    rw [hk]
    have : (0 : ℤ) < p.R := by exact_mod_cast hR
    positivity
  have kr : (k : ℝ) = 4 * p.R * 100000000000000000000 := by
    rw [hk]
    push_cast
    ring
  have a := fl1 (piN * p.N0 * dD) k0
  have b := fl1 (piN * p.W * dD) k0
  have c := pi_near
  unfold Pl.x4
  rw [← hk]
  refine Sc.is_of ?_
  have en : n = (p.N0 + p.W * v) / p.R := by
    rw [eq_div_iff R0.ne', mul_comm]
    exact hp
  have e : (dD : ℝ) * (Real.pi * n / 4) - ev4 v ⟨piN * p.N0 * dD / k, piN * p.W * dD / k, 0, 0⟩ =
      (dD : ℝ) * n / 4 * (Real.pi - (piN : ℝ) / 100000000000000000000) +
      (((piN * p.N0 * dD : ℤ) : ℝ) / k - ((piN * p.N0 * dD / k : ℤ) : ℝ)) +
      v * (((piN * p.W * dD : ℤ) : ℝ) / k - ((piN * p.W * dD / k : ℤ) : ℝ)) := by
    unfold ev4
    rw [kr, en]
    push_cast
    field_simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ?_ a))
    (?_ : _ ≤ (1 : ℝ))).trans (?_ : (1 : ℝ) + 1 + 1 ≤ _))
  · rw [abs_mul, abs_of_nonneg (by have := d_pos; positivity)]
    have t : (dD : ℝ) * n / 4 ≤ dD := by
      have := d_pos
      nlinarith
    refine (mul_le_mul t c (abs_nonneg _) d_pos.le).trans ?_
    unfold dD
    norm_num
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans b
  · norm_num

noncomputable def cosS (y : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => 1 - y * cosS y k / ((13 - 2 * k) * (14 - 2 * k) : ℕ)

theorem cosH_is (hv : |v| ≤ 1) {y : Sc} {a : ℝ} (h : y.Is v a) :
    ∀ k : ℕ, (cosH y k).Is v (cosS a k)
  | 0 => (Sc.is_int 1).congr (by simp [cosS])
  | k + 1 => ((Sc.is_int 1).add hv (((h.mul hv (cosH_is hv h k)).dvn hv _).sm hv (-1))).congr (by
      simp only [cosS]
      push_cast
      ring)

theorem Sc.Is.dbl (hv : |v| ≤ 1) {c : Sc} {x : ℝ} (h : c.Is v (Real.cos x)) :
    c.dbl.Is v (Real.cos (2 * x)) :=
  (((h.mul hv h).sm hv 2).add hv (Sc.is_int (-1))).congr (by
    rw [Real.cos_two_mul]
    push_cast
    ring)

theorem cos_taylor {x : ℝ} (hx : |x| ≤ 1) : |Real.cos x - cosS (x * x) 7| ≤ 1 / dD := by
  have h := Complex.exp_bound (x := (x : ℂ) * Complex.I) (by simpa using hx) (n := 16) (by norm_num)
  have r := (Complex.abs_re_le_norm _).trans h
  have e : (∑ m ∈ Finset.range 16, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re =
      cosS (x * x) 7 := by
    have t : ∀ m : ℕ, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
        ((x ^ m / m.factorial : ℝ) : ℂ) * Complex.I ^ m := by
      intro m
      push_cast
      rw [mul_pow]
      ring
    have r0 : ∀ (m : ℕ) (y : ℝ), ((y : ℂ) * Complex.I ^ (4 * m)).re = y := fun m y => by
      rw [pow_mul, Complex.I_pow_four, one_pow, mul_one, Complex.ofReal_re]
    have r1 : ∀ (m : ℕ) (y : ℝ), ((y : ℂ) * Complex.I ^ (4 * m + 1)).re = 0 := fun m y => by
      rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul, pow_one]
      simp
    have r2 : ∀ (m : ℕ) (y : ℝ), ((y : ℂ) * Complex.I ^ (4 * m + 2)).re = -y := fun m y => by
      rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul, Complex.I_sq]
      simp
    have r3 : ∀ (m : ℕ) (y : ℝ), ((y : ℂ) * Complex.I ^ (4 * m + 3)).re = 0 := fun m y => by
      rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul, Complex.I_pow_three]
      simp
    simp only [t]
    rw [Complex.re_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [r0 0, r1 0, r2 0, r3 0, r0 1, r1 1, r2 1, r3 1, r0 2, r1 2, r2 2, r3 2, r0 3, r1 3, r2 3, r3 3]
    simp only [cosS, Nat.factorial]
    norm_num
    ring
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, e] at r
  refine r.trans ?_
  have n1 : ‖(x : ℂ) * Complex.I‖ ^ 16 ≤ 1 := by
    refine pow_le_one₀ (norm_nonneg _) ?_
    simpa using hx
  refine (mul_le_of_le_one_left (by positivity) n1).trans ?_
  unfold dD
  norm_num [Nat.factorial]

/-- cos πn -/
theorem co_is {p : Pl} {n : ℝ} (hv : |v| ≤ 1) (hp : p.At n v) (hR : 0 < p.R) (h0 : 0 < n)
    (h1 : n < 1) : p.co.Is v (Real.cos (Real.pi * n)) := by
  have x := x4_is hv hp hR h0 h1
  have h := cosH_is hv (x.mul hv x) 7
  have t : |Real.pi * n / 4| ≤ 1 := by
    have := Real.pi_pos
    have := Real.pi_lt_four
    rw [abs_of_pos (by positivity)]
    nlinarith
  have c : ((cosH (p.x4.mul p.x4) 7).add (Sc.of V4.z 1)).Is v (Real.cos (Real.pi * n / 4)) := by
    have k : (Sc.of V4.z 1).Is v
        (Real.cos (Real.pi * n / 4) - cosS (Real.pi * n / 4 * (Real.pi * n / 4)) 7) := by
      refine Sc.is_of ?_
      have z : ev4 v V4.z = 0 := by simp [ev4, V4.z]
      rw [z, sub_zero, abs_mul, abs_of_pos d_pos]
      have := mul_le_mul_of_nonneg_left (cos_taylor t) d_pos.le
      rw [mul_one_div_cancel d_pos.ne'] at this
      simpa using this
    exact (h.add hv k).congr (by ring)
  exact ((c.dbl hv).dbl hv).congr (by
    congr 1
    ring)

end FHTZeros.TM
