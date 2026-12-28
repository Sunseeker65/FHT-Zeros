import FHTZeros.Recip

/-!
# Integrals, values at s = 1 and exponentials of the series at the bang
-/

namespace FHTZeros.TM
open Polynomial MeasureTheory
set_option linter.unusedVariables false

variable {n v : ℝ} {S S' S'' : ℕ → ℕ → Prop} {f g : ℝ → ℝ}

/-! ### Multiplication by a scalar -/

theorem rget_scR (s : Row) : ∀ (l : List Row) (j0 j : ℕ), j < l.length →
    rget (scR s j0 l) j = mkR (j0 + j + 1) (s.P * (rget l j).P) (erm s (rget l j))
  | [], _, _, h => absurd h (by simp)
  | r :: l, j0, 0, _ => rfl
  | r :: l, j0, j + 1, h => by
      have := rget_scR s l (j0 + 1) j (by simpa using h)
      rw [scR, rget, this, show j0 + 1 + j = j0 + (j + 1) by ring]
      rfl

theorem len_scR (s : Row) : ∀ (l : List Row) (j0 : ℕ), (scR s j0 l).length = l.length
  | [], _ => rfl
  | r :: l, j0 => by simp [scR, len_scR s l]

theorem scB_ok (s : Row) : ∀ l : List Row, scB s l = true → ∀ j, j < l.length →
    s.n * (rget l j).n < hH
  | [], _, _, h => absurd h (by simp)
  | r :: l, e, 0, _ => by
      simp only [scB, Bool.and_eq_true, Nat.blt_eq] at e
      exact e.1
  | r :: l, e, j + 1, h => by
      simp only [scB, Bool.and_eq_true, Nat.blt_eq] at e
      exact scB_ok s l e.2 j (by simpa using h)

theorem Nm.Is.sc (hn : 0 < n) (hv : |v| ≤ 1) {a : Nm} {c : Sc} {k : ℝ} (hc : c.Is v k)
    (ha : a.Is n v S f) : (Nm.sc c a).Is n v S fun s => k * f s := fun q => by
  have q' : (c.g = true ∧ a.g = true) ∧ scB c.r a.rs = true := by simpa [Nm.sc] using q
  obtain ⟨l, p, a1, a2, a3⟩ := ha q'.1.2
  have h := (hc q'.1.1).poly
  have B := scB_ok _ _ q'.2
  refine ⟨?_, fun j => C k * p j, fun j => ?_, fun j i d => a2 j i fun e => d ?_, fun s s0 s1 => ?_⟩
  · show (scR c.r 0 a.rs).length ≤ jJ
    rwa [len_scR]
  · show (rget (scR c.r 0 a.rs) j).Has X (C v) l1 (j + 1) _
    by_cases hj : j < a.rs.length
    · rw [rget_scR _ _ _ _ hj, _root_.zero_add]
      refine Rep.mk (size_poly hv) ((Rep.mul (M := 0) (M' := j) h.ok (a1 j).ok).mono (by omega) le_rfl) (B j hj) ?_
      have := h.erm (size_poly hv) (a1 j)
      rw [show ((dD : ℕ) : ℝ[X]) * (C k * p j) = C ((dD : ℝ) * k) * p j by
        rw [C_mul]
        simp [mul_assoc]]
      exact this
    · have z : p j = 0 := Has.gone hv (a1 j) (by omega)
      show (rget (scR c.r 0 a.rs) j).Has X (C v) l1 (j + 1) (C k * p j)
      rw [z, mul_zero, rget_ge _ _ (by rw [len_scR]; omega)]
      exact Row.Has.zero (size_poly hv) _
  · rw [coeff_C_mul, e, mul_zero]
  · have e : (dD : ℝ) * (k * f s) - ∑ j ∈ Finset.range jJ, s ^ j * (C k * p j).eval (s ^ n) =
        k * ((dD : ℝ) * f s - ∑ j ∈ Finset.range jJ, s ^ j * (p j).eval (s ^ n)) := by
      simp only [eval_mul, eval_C]
      rw [mul_sub, Finset.mul_sum]
      exact congrArg₂ (fun x y : ℝ => x - y) (by ring) (Finset.sum_congr rfl fun j _ => by ring)
    rw [e, abs_mul]
    have k1 : |k| ≤ (c.r.sz : ℝ) / dD := by
      have := Has.sz hv h
      rw [l1_C, abs_mul, abs_of_pos d_pos] at this
      rw [le_div_iff₀ d_pos, mul_comm]
      exact this
    have sJ : 0 ≤ s ^ jJ := pow_nonneg s0 _
    have h1 := mul_le_mul k1 (a3 s s0 s1) (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) d_pos.le)
    have h2 := mul_le_mul_of_nonneg_right (nat_div_ge ((c.r.n + c.r.e) * a.ep)) sJ
    refine h1.trans (Eq.trans_le ?_ h2)
    unfold Row.sz
    push_cast
    ring

/-! ### Integrals -/

theorem eL_zrs (v : ℝ) (l : List V4) : ∀ d : ℕ, eL (X : ℝ[X]) (C v) (zrs d l) = X ^ d * eL X (C v) l
  | 0 => by simp [zrs]
  | d + 1 => by
      rw [zrs, eL, eL_zrs v l d]
      simp [ev4, V4.z, pow_succ']
      ring

theorem len_zrs (l : List V4) : ∀ d : ℕ, (zrs d l).length = l.length + d
  | 0 => rfl
  | d + 1 => by simp [zrs, len_zrs l d]; ring

/-- ∫ s^(d−1+dn) s^j p(s^n) as polynomial in s^n. -/
noncomputable def prP (n : ℝ) (d j : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), monomial (i + d) (p.coeff i / (((j + d : ℕ) : ℝ) + ((d + i : ℕ) : ℝ) * n))

theorem prP_coeff (n : ℝ) (d j : ℕ) (p : ℝ[X]) (i : ℕ) : (prP n d j p).coeff i =
    if d ≤ i then p.coeff (i - d) / (((j + d : ℕ) : ℝ) + ((i : ℕ) : ℝ) * n) else 0 := by
  unfold prP
  rw [finsetSum_coeff]
  simp only [coeff_monomial_apply]
  by_cases h : d ≤ i
  · simp only [h, ite_true]
    by_cases k : i - d < p.natDegree + 1
    · rw [Finset.sum_eq_single (i - d)]
      · rw [ite_eq_left (by omega), show d + (i - d) = i by omega]
      · intro b _ hb
        rw [ite_eq_right (by omega)]
      · intro hb
        exact absurd (Finset.mem_range.2 k) hb
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
      refine Finset.sum_eq_zero fun b hb => ?_
      have := Finset.mem_range.1 hb
      rw [ite_eq_right (by omega)]
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right (by omega)]

/-- The same without the factor x^d. -/
noncomputable def prU (n : ℝ) (d j : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), monomial i (p.coeff i / (((j + d : ℕ) : ℝ) + ((d + i : ℕ) : ℝ) * n))

theorem prU_coeff (n : ℝ) (d j : ℕ) (p : ℝ[X]) (i : ℕ) : (prU n d j p).coeff i =
    p.coeff i / (((j + d : ℕ) : ℝ) + ((d + i : ℕ) : ℝ) * n) := by
  unfold prU
  rw [finsetSum_coeff]
  simp only [coeff_monomial_apply]
  by_cases k : i < p.natDegree + 1
  · rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]
    · intro b _ hb
      rw [ite_eq_right hb]
    · intro hb
      exact absurd (Finset.mem_range.2 k) hb
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
    refine Finset.sum_eq_zero fun b hb => ?_
    have := Finset.mem_range.1 hb
    rw [ite_eq_right (by omega)]

theorem prP_U (n : ℝ) (d j : ℕ) (p : ℝ[X]) : prP n d j p = X ^ d * prU n d j p := by
  ext i
  rw [prP_coeff, coeff_X_pow_mul', prU_coeff]
  by_cases h : d ≤ i
  · rw [ite_eq_left h, ite_eq_left h, show d + (i - d) = i by omega]
  · rw [ite_eq_right h, ite_eq_right h]

theorem Row.Has.shf (hv : |v| ≤ 1) {r : Row} {M : ℕ} {p : ℝ[X]} (h : r.Has X (C v) l1 M p) (d : ℕ) :
    (r.shf d).Has X (C v) l1 (M + d) (X ^ d * p) := by
  have z : ∀ d : ℕ, pkL (zrs d r.F) = pkL r.F * ((bB7 ^ d : ℕ) : ℤ) := by
    intro d
    induction d with
    | zero => simp [zrs]
    | succ d ih =>
      simp only [zrs, pkL, ih, pk4, V4.z]
      push_cast
      ring
  have k : ∀ d : ℕ, nL (zrs d r.F) = nL r.F := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      simp only [zrs, nL, List.map_cons, List.sum_cons] at *
      rw [ih]
      simp [V4.n, V4.z]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · show r.P * ((bB7 ^ d : ℕ) : ℤ) = pkL (zrs d r.F)
    rw [z, h.ok.P]
  · show nL (zrs d r.F) ≤ r.n
    rw [k]
    exact h.ok.n
  · show (zrs d r.F).length ≤ M + d
    rw [len_zrs]
    have := h.ok.l
    omega
  · show l1 (X ^ d * p - eL X (C v) (zrs d r.F)) ≤ r.e
    rw [eL_zrs, ← mul_sub]
    have a : ∀ (d : ℕ) (q : ℝ[X]), l1 (X ^ d * q) ≤ l1 q := by
      intro d
      induction d with
      | zero => intro q; simp
      | succ d ih =>
        intro q
        rw [pow_succ', mul_assoc]
        exact ((size_poly hv).xm _).trans (ih q)
    exact (a d _).trans h.h

/-- The error `prE` of the numbers R/(A + Bν) in a row. -/
theorem prE_ok (hv : |v| ≤ 1) {R N0 W d jd i : ℕ} (hR : 0 < R) (h2 : 2 * W ≤ R + N0) (hd : 0 < d) (hi : d + i ≤ jd) :
    |(dD : ℝ) * R / (((jd * R + d * N0 + i * N0 : ℕ) : ℝ) + ((d * W + i * W : ℕ) : ℝ) * v) -
      ev4 v (rcw R (jd * R + d * N0 + i * N0) (d * W + i * W))| ≤ (prE R N0 W jd : ℕ) := by
  obtain ⟨m, hm⟩ : ∃ m, m = d + i := ⟨_, rfl⟩
  rw [show jd * R + d * N0 + i * N0 = jd * R + m * N0 by rw [hm]; ring, show d * W + i * W = m * W by rw [hm]; ring]
  have jp : 0 < jd := by omega
  have jR : 0 < jd * R := Nat.mul_pos jp hR
  have mW : 2 * (m * W) ≤ jd * R + m * N0 := by
    have a := Nat.mul_le_mul_left m h2
    have b : m * R ≤ jd * R := Nat.mul_le_mul_right _ (by omega)
    rw [mul_add] at a
    have c : m * (2 * W) = 2 * (m * W) := by ring
    omega
  have lt : m * W < jd * R + m * N0 := by omega
  have e := rcw_err hv R (jd * R + m * N0) (m * W) lt
  refine e.trans ?_
  obtain ⟨A, hA⟩ : ∃ A, A = jd * R + m * N0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = m * W := ⟨_, rfl⟩
  rw [← hA, ← hB] at lt ⊢
  have A0 : 0 < A := by omega
  have Ar : (0 : ℝ) < A := by exact_mod_cast A0
  have Br : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have ABr : (0 : ℝ) < (A : ℝ) - B := by
    have : (B : ℝ) < A := by exact_mod_cast lt
    linarith
  have D := d_pos
  have Rr : (0 : ℝ) < R := by exact_mod_cast hR
  have jr : (0 : ℝ) < jd := by exact_mod_cast jp
  have fl : ∀ x : ℕ, ∀ y : ℝ, (x : ℝ) ≤ y → ((x * B / A : ℕ) : ℝ) ≤ y * (B / A) := fun x y hx => by
    refine (Nat.cast_div_le).trans ?_
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hx (by positivity)
  have a0 : ((dD * R / A : ℕ) : ℝ) ≤ dD * R / A := by
    have := Nat.cast_div_le (α := ℝ) (m := dD * R) (n := A)
    push_cast at this
    exact this
  have a3 := fl _ _ (fl _ _ (fl _ _ a0))
  -- B / A ≤ W / Q
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = R + N0 := ⟨_, rfl⟩
  have Q0 : (0 : ℝ) < Q := by rw [hQ]; exact_mod_cast (by omega : 0 < R + N0)
  have QW : (0 : ℝ) < (Q : ℝ) - W := by
    have : (W : ℝ) < Q := by rw [hQ]; exact_mod_cast (by omega : W < R + N0)
    linarith
  have ratio : (B : ℝ) / A ≤ W / Q := by
    rw [div_le_div_iff₀ Ar Q0]
    have : B * Q ≤ W * A := by
      rw [hA, hB, hQ]
      have : m * W * R ≤ jd * W * R := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      nlinarith
    exact_mod_cast this
  have den : (R : ℝ) * ((Q - W) * jd) ≤ Q * (A - B) := by
    have eA : (A : ℝ) = jd * R + m * N0 := by rw [hA]; push_cast; ring
    have eB : (B : ℝ) = m * W := by rw [hB]; push_cast; ring
    have eQ : (Q : ℝ) = R + N0 := by rw [hQ]; push_cast; ring
    have mj : (m : ℝ) ≤ jd := by exact_mod_cast (by omega : m ≤ jd)
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have N0' : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _
    have W0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    rcases le_total (W : ℝ) N0 with c | c
    · have a : (jd : ℝ) * R ≤ A - B := by
        rw [eA, eB]
        nlinarith
      have b : (R : ℝ) * ((Q - W) * jd) ≤ Q * (jd * R) := by
        have : (0 : ℝ) ≤ R * (W * jd) := by positivity
        nlinarith
      exact b.trans (mul_le_mul_of_nonneg_left a Q0.le)
    · have a : ((Q : ℝ) - W) * jd ≤ A - B := by
        rw [eA, eB, eQ]
        nlinarith
      refine (mul_le_mul_of_nonneg_left a Rr.le).trans (mul_le_mul_of_nonneg_right ?_ ABr.le)
      rw [eQ]
      linarith
  have bA : (B : ℝ) ≤ A - B := by
    have : 2 * B ≤ A := by omega
    have : ((2 * B : ℕ) : ℝ) ≤ A := by exact_mod_cast this
    push_cast at this
    linarith
  have main : (B : ℝ) * ((dD * R / A * B / A * B / A * B / A : ℕ) : ℝ) / (A - B) ≤
      dD * W ^ 4 / (Q ^ 3 * (Q - W) * jd) := by
    calc (B : ℝ) * ((dD * R / A * B / A * B / A * B / A : ℕ) : ℝ) / (A - B)
        ≤ B * (dD * R / A * (B / A) * (B / A) * (B / A)) / (A - B) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a3 Br) ABr.le
      _ = dD * (B / A) ^ 4 * (R / (A - B)) := by field_simp
      _ ≤ dD * (W / Q) ^ 4 * (Q / ((Q - W) * jd)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ratio 4) D.le) ?_ (by positivity)
            (by positivity)
          rw [div_le_div_iff₀ ABr (by positivity)]
          exact den
      _ = _ := by field_simp
  have split : (4 * (A : ℝ) + B * ((dD * R / A * B / A * B / A * B / A : ℕ) : ℝ)) / (A - B) =
      4 + 4 * (B / (A - B)) + B * ((dD * R / A * B / A * B / A * B / A : ℕ) : ℝ) / (A - B) := by
    field_simp
    ring
  have b1 : (B : ℝ) / (A - B) ≤ 1 := (div_le_one ABr).2 bA
  have den0 : 0 < Q ^ 3 * (Q - W) * jd := by
    have : 0 < Q := by exact_mod_cast Q0
    have : 0 < Q - W := by omega
    positivity
  have fin : (dD : ℝ) * W ^ 4 / (Q ^ 3 * (Q - W) * jd) ≤ ((dD * W ^ 4 / (Q ^ 3 * (Q - W) * jd) : ℕ) : ℝ) + 1 := by
    have t := Nat.lt_div_mul_add (a := dD * W ^ 4) den0
    have t2 : ((dD * W ^ 4 : ℕ) : ℝ) ≤ ((dD * W ^ 4 / (Q ^ 3 * (Q - W) * jd) * (Q ^ 3 * (Q - W) * jd) + Q ^ 3 * (Q - W) * jd : ℕ) : ℝ) := by
      exact_mod_cast t.le
    have c : ((Q - W : ℕ) : ℝ) = (Q : ℝ) - W := Nat.cast_sub (by omega)
    rw [div_le_iff₀ (by positivity)]
    push_cast [c] at t2 ⊢
    linarith
  have de : ((prE R N0 W jd : ℕ) : ℝ) = 12 + ((dD * W ^ 4 / (Q ^ 3 * (Q - W) * jd) : ℕ) : ℝ) := by
    rw [hQ, ← Nat.cast_ofNat, ← Nat.cast_add]
    rfl
  rw [de, split]
  linarith

theorem prRow_ok (hv : |v| ≤ 1) (hn : 0 < n) {p : Pl} (hp : p.At n v) (hR : 0 < p.R) (h0 : 0 ≤ p.N0) (h1 : 0 ≤ p.W)
    (h2 : 2 * p.W.toNat ≤ p.R + p.N0.toNat) (d j : ℕ) (hd : 0 < d) {r : Row} {P : ℝ[X]} (h : r.Has X (C v) l1 (j + 1) P)
    (sz : r.n * (4 * dD) < hH) : (prRow p.R p.N0.toNat p.W.toNat d j r).Has X (C v) l1 (j + d + 1) (prP n d j P) := by
  obtain ⟨R, eR⟩ : ∃ R, R = p.R := ⟨_, rfl⟩
  obtain ⟨N0, eN⟩ : ∃ N0, N0 = p.N0.toNat := ⟨_, rfl⟩
  obtain ⟨W, eW⟩ : ∃ W, W = p.W.toNat := ⟨_, rfl⟩
  have nv : (R : ℝ) * n = N0 + W * v := by
    have a : ((N0 : ℕ) : ℤ) = p.N0 := by rw [eN]; exact Int.toNat_of_nonneg h0
    have b : ((W : ℕ) : ℤ) = p.W := by rw [eW]; exact Int.toNat_of_nonneg h1
    have : (p.R : ℝ) * n = p.N0 + p.W * v := hp
    rw [← a, ← b, ← eR] at this
    exact_mod_cast this
  rw [← eR] at hR h2 ⊢
  rw [← eN, ← eW] at h2 ⊢
  have dp : 0 < dD := by unfold dD; norm_num
  have nh : r.n < hH := by nlinarith
  have jd0 : 0 < j + d := by omega
  obtain ⟨L, hL⟩ : ∃ L, L = rcL R N0 W ((j + d) * R + d * N0) (d * W) r.F := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (r.P + (off (j + 1) : ℕ)).toNat := ⟨_, rfl⟩
  have T1 : (T : ℤ) = pkL r.F + (off (j + 1) : ℕ) := by
    rw [hT, Int.toNat_of_nonneg (h.ok.pk.pos nh).1, h.ok.P]
  have S := prS_eq R N0 W (j + 1) r.F ((j + d) * R + d * N0) (d * W) T h.ok.l (h.ok.n.trans_lt nh) T1
  rw [← hL] at S
  have lL : L.length ≤ j + 1 := by rw [hL, len_rcL]; exact h.ok.l
  have nN : nL7 L ≤ r.n * (4 * dD) := by
    rw [hL]
    refine (n_rcL R N0 W r.F _ _ (fun i hi => ?_) ?_).trans (Nat.mul_le_mul_right _ h.ok.n)
    · have il := h.ok.l
      have a := Nat.mul_le_mul_left (d + i) (by omega : W ≤ R + N0)
      have b : (d + i) * R ≤ (j + d) * R := Nat.mul_le_mul_right _ (by omega)
      rw [mul_add, add_mul d i N0, add_mul d i W] at a
      omega
    · have := Nat.le_mul_of_pos_left R jd0
      omega
  have rep : Rep (X : ℝ[X]) (C v) (j + 1) (r.n * (4 * dD)) (eL7 (bB7 : ℤ) (bB : ℤ) L) (eL7 X (C v) L) :=
    ⟨L, lL, nN, rfl, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = prS R N0 W (j + 1) ((j + d) * R + d * N0) (d * W) T := ⟨_, rfl⟩
  rw [← hq] at S
  obtain ⟨o1, o2⟩ := (show Pk (j + 1) (r.n * (4 * dD)) (eL7 (bB7 : ℤ) (bB : ℤ) L) from ⟨L, lL, nN, rfl⟩).pos sz
  have T2 : ((lo (sM (j + 1)) (q.1 + off (j + 1) - q.2) : ℕ) : ℤ) = eL7 (bB7 : ℤ) (bB : ℤ) L + (off (j + 1) : ℕ) := by
    have le : q.2 ≤ q.1 + off (j + 1) := by
      rw [← S] at o1
      omega
    have e : ((q.1 + off (j + 1) - q.2 : ℕ) : ℤ) = eL7 (bB7 : ℤ) (bB : ℤ) L + (off (j + 1) : ℕ) := by
      rw [← S]
      omega
    rw [lo_eq, ← bB7_two, Int.natCast_mod, e, Int.emod_eq_of_lt o1 (by exact_mod_cast o2)]
  have H := Rep.mkN (size_poly hv) rep sz T2 (p := prU n d j P) (e := r.n * prE R N0 W (j + d) + r.e * (dD / (j + d) + 1)) ?_
  · have := H.shf hv d
    rw [← prP_U, show j + 1 + d = j + d + 1 by ring] at this
    rw [hq, hT] at this
    exact this
  -- the error
  obtain ⟨K, hK⟩ : ∃ K, K = P.natDegree + r.F.length + (eL X (C v) r.F).natDegree + (eL7 X (C v) L).natDegree + 1 := ⟨_, rfl⟩
  have co : ∀ i, (((dD : ℕ) : ℝ[X]) * prU n d j P - eL7 X (C v) L).coeff i =
      (dD : ℝ) * (P.coeff i / (((j + d : ℕ) : ℝ) + ((d + i : ℕ) : ℝ) * n)) -
      ev4 v (r.F.getD i V4.z) * ev4 v (rcw R ((j + d) * R + d * N0 + i * N0) (d * W + i * W)) := by
    intro i
    rw [coeff_sub, coeff_eL7, hL, getD_rcL, ← C_eq_natCast, coeff_C_mul, prU_coeff]
  have dg : (((dD : ℕ) : ℝ[X]) * prU n d j P - eL7 X (C v) L).natDegree < K := by
    rw [hK]
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_)
    rw [co, coeff_eq_zero_of_natDegree_lt (by omega), List.getD_eq_default _ _ (by omega)]
    simp [ev4, V4.z]
  rw [l1_eq dg]
  have b2 : ∑ i ∈ Finset.range K, |P.coeff i - ev4 v (r.F.getD i V4.z)| ≤ r.e := by
    have h2 := h.h
    rw [l1_eq (M := K)] at h2
    · simpa only [coeff_sub, coeff_eL] using h2
    · rw [hK]
      refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_)
      rw [coeff_sub, coeff_eL, coeff_eq_zero_of_natDegree_lt (by omega), List.getD_eq_default _ _ (by omega)]
      simp [ev4, V4.z]
  have b3 : ∑ i ∈ Finset.range K, |ev4 v (r.F.getD i V4.z)| ≤ r.n := by
    have a : ∀ (l : List V4) (K : ℕ), ∑ i ∈ Finset.range K, |ev4 v (l.getD i V4.z)| ≤ nL l := by
      intro l
      induction l with
      | nil => intro K; simp [ev4, V4.z]
      | cons w l ih =>
        intro K
        cases K with
        | zero => simp
        | succ K =>
          rw [Finset.sum_range_succ']
          simp only [List.getD_cons_succ, List.getD_cons_zero]
          have := (size_real (x := 0) (by simp) hv).ev4 w
          have e : ((nL (w :: l) : ℕ) : ℝ) = nL l + w.n := by
            simp only [nL, List.map_cons, List.sum_cons]
            push_cast
            ring
          rw [e]
          exact add_le_add (ih K) this
    exact (a _ _).trans (by exact_mod_cast h.ok.n)
  have R0 : (0 : ℝ) < R := by exact_mod_cast hR
  have j0 : (0 : ℝ) < ((j + d : ℕ) : ℝ) := by exact_mod_cast jd0
  have key : ∀ i ∈ Finset.range K, |(((dD : ℕ) : ℝ[X]) * prU n d j P - eL7 X (C v) L).coeff i| ≤
      |ev4 v (r.F.getD i V4.z)| * (prE R N0 W (j + d) : ℕ) +
      |P.coeff i - ev4 v (r.F.getD i V4.z)| * ((dD / (j + d) + 1 : ℕ) : ℝ) := by
    intro i _
    rw [co]
    have pos : 0 < ((j + d : ℕ) : ℝ) + ((d + i : ℕ) : ℝ) * n := by positivity
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ((j + d : ℕ) : ℝ) + ((d + i : ℕ) : ℝ) * n := ⟨_, rfl⟩
    rw [← hδ] at pos ⊢
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ev4 v (rcw R ((j + d) * R + d * N0 + i * N0) (d * W + i * W)) := ⟨_, rfl⟩
    rw [← hρ]
    have e : (dD : ℝ) * (P.coeff i / δ) - ev4 v (r.F.getD i V4.z) * ρ =
        ev4 v (r.F.getD i V4.z) * (dD / δ - ρ) + (P.coeff i - ev4 v (r.F.getD i V4.z)) * (dD / δ) := by
      field_simp
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    · by_cases ii : i < r.F.length
      · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have := prE_ok hv hR h2 hd (jd := j + d) (i := i) (by have := h.ok.l; omega)
        rw [← hρ] at this
        rw [show (dD : ℝ) / δ = dD * R / (((((j + d) * R + d * N0 + i * N0 : ℕ)) : ℝ) + ((d * W + i * W : ℕ) : ℝ) * v) by
          rw [show (((((j + d) * R + d * N0 + i * N0 : ℕ)) : ℝ) + ((d * W + i * W : ℕ) : ℝ) * v) = R * δ by
            rw [hδ]
            push_cast
            linear_combination (-((d : ℝ) + i)) * nv]
          field_simp]
        exact this
      · rw [List.getD_eq_default _ _ (by omega)]
        simp [ev4, V4.z]
    · rw [abs_of_pos (div_pos d_pos pos)]
      have t := Nat.lt_div_mul_add (a := dD) jd0
      have t2 : ((dD : ℕ) : ℝ) ≤ ((dD / (j + d) + 1 : ℕ) : ℝ) * ((j + d : ℕ) : ℝ) := by
        have : dD ≤ (dD / (j + d) + 1) * (j + d) := by
          rw [add_mul, one_mul]
          exact t.le
        exact_mod_cast this
      rw [div_le_iff₀ pos]
      refine t2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [hδ]
      exact le_add_of_nonneg_right (by positivity)
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have f1 := mul_le_mul_of_nonneg_right b3 (Nat.cast_nonneg (α := ℝ) (prE R N0 W (j + d)))
  have f2 := mul_le_mul_of_nonneg_right b2 (Nat.cast_nonneg (α := ℝ) (dD / (j + d) + 1))
  push_cast at f1 f2 ⊢
  linarith

theorem rget_prR (R N0 W d : ℕ) : ∀ (l : List Row) (j0 j : ℕ), j < l.length →
    rget (prR R N0 W d j0 l) j = prRow R N0 W d (j0 + j) (rget l j)
  | [], _, _, h => absurd h (by simp)
  | r :: l, j0, 0, _ => rfl
  | r :: l, j0, j + 1, h => by
      have := rget_prR R N0 W d l (j0 + 1) j (by simpa using h)
      show rget (prR R N0 W d (j0 + 1) l) j = _
      rw [this, show j0 + 1 + j = j0 + (j + 1) by ring]
      rfl

theorem len_prR (R N0 W d : ℕ) : ∀ (l : List Row) (j0 : ℕ), (prR R N0 W d j0 l).length = l.length
  | [], _ => rfl
  | r :: l, j0 => by simp [prR, len_prR R N0 W d l]

theorem sz_le (l : List Row) (j : ℕ) : (rget l j).n ≤ szR l :=
  ((Nat.le_add_right _ _).trans (Finset.single_le_sum (f := fun k => (rget l k).sz) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_self j)))).trans (szR_ge l _)

theorem rget_zrR (l : List Row) : ∀ d j : ℕ, rget (zrR d l) j = if d ≤ j then rget l (j - d) else Row.zero
  | 0, j => by simp [zrR]
  | d + 1, 0 => by simp [zrR, rget]
  | d + 1, j + 1 => by
      rw [zrR, rget, rget_zrR l d j]
      simp

theorem len_zrR (l : List Row) : ∀ d : ℕ, (zrR d l).length = l.length + d
  | 0 => rfl
  | d + 1 => by simp [zrR, len_zrR l d]; ring

/-- The integral of one row. -/
theorem prP_int (hn : 0 < n) (d j : ℕ) (hd : 0 < d) (P : ℝ[X]) {s : ℝ} (s0 : 0 ≤ s) :
    ∫ y in (0 : ℝ)..s, y ^ (d - 1) * (y ^ n) ^ d * (y ^ j * P.eval (y ^ n)) =
      s ^ (j + d) * (prP n d j P).eval (s ^ n) := by
  have e : ∀ y : ℝ, y ^ (d - 1) * (y ^ n) ^ d * (y ^ j * P.eval (y ^ n)) =
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (y ^ (j + d - 1) * (y ^ n) ^ (d + i)) := by
    intro y
    rw [eval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show j + d - 1 = (d - 1) + j by omega, pow_add, pow_add]
    ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun i _ => (word_cont hn (P.coeff i) (j + d - 1) (d + i)).intervalIntegrable _ _]
  unfold prP
  rw [eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, word_int hn _ _ s0, eval_monomial,
    show j + d - 1 + 1 = j + d by omega, show ((j + d - 1 : ℕ) : ℝ) + 1 = ((j + d : ℕ) : ℝ) by
      rw [← Nat.cast_add_one]
      congr 1
      omega, show d + i = i + d by ring]
  ring

theorem Nm.Is.pr (hn : 0 < n) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) {a : Nm} (d : ℕ) (dJ : d ≤ jJ)
    (ha : a.Is n v S f) (hf : Continuous f) (hS : ∀ j i, S j i → S' (j + d) (i + d)) :
    (a.pr p d).Is n v S' fun s => ∫ y in (0 : ℝ)..s, y ^ (d - 1) * (y ^ n) ^ d * f y := fun q => by
  have q' : (((((a.g = true ∧ 0 < d) ∧ 0 < p.R) ∧ 2 * p.W.toNat ≤ p.R + p.N0.toNat) ∧ 0 ≤ p.W) ∧ 0 ≤ p.N0) ∧
      szR a.rs * (4 * dD) < hH := by
    simp only [Nm.pr, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq] at q
    exact q
  obtain ⟨⟨⟨⟨⟨⟨ag, hd⟩, hR⟩, h2⟩, h1⟩, h0⟩, hs⟩ := q'
  obtain ⟨l, P, a1, a2, a3⟩ := ha ag
  obtain ⟨L, hL⟩ : ∃ L, L = prR p.R p.N0.toNat p.W.toNat d 0 a.rs := ⟨_, rfl⟩
  have lL : L.length = a.rs.length := by rw [hL, len_prR]
  have T : (a.pr p d).rs = zrR d (L.take (jJ - d)) := by rw [hL]; rfl
  have E : (a.pr p d).ep = a.ep + szR (L.drop (jJ - d)) := by rw [hL]; rfl
  have H : ∀ j, (rget L j).Has X (C v) l1 (j + d + 1) (prP n d j (P j)) := by
    intro j
    by_cases h : j < a.rs.length
    · rw [hL, rget_prR _ _ _ _ _ _ _ h, _root_.zero_add]
      exact prRow_ok hv hn hp hR h0 h1 h2 d j hd (a1 j) ((Nat.mul_le_mul_right _ (sz_le a.rs j)).trans_lt hs)
    · have z : P j = 0 := Has.gone hv (a1 j) (by omega)
      rw [rget_ge _ _ (by omega), z]
      have : prP n d j 0 = 0 := by simp [prP]
      rw [this]
      exact Row.Has.zero (size_poly hv) _
  refine ⟨?_, fun j => if d ≤ j ∧ j < jJ then prP n d (j - d) (P (j - d)) else 0, fun j => ?_,
    fun j i k => ?_, fun s s0 s1 => ?_⟩
  · rw [T, len_zrR, List.length_take]
    omega
  · rw [T, rget_zrR]
    beta_reduce
    by_cases h : d ≤ j
    · by_cases h2 : j < jJ
      · rw [ite_eq_left h, ite_eq_left ⟨h, h2⟩, rget_take _ _ _ (by omega)]
        have := H (j - d)
        rwa [show j - d + d + 1 = j + 1 by omega] at this
      · rw [ite_eq_left h, ite_eq_right (by omega), rget_ge _ _ (by rw [List.length_take]; omega)]
        exact Row.Has.zero (size_poly hv) _
    · rw [ite_eq_right h, ite_eq_right (by omega)]
      exact Row.Has.zero (size_poly hv) _
  · beta_reduce at k
    by_cases h : d ≤ j ∧ j < jJ
    · rw [ite_eq_left h, prP_coeff] at k
      by_cases h2 : d ≤ i
      · rw [ite_eq_left h2] at k
        have := hS _ _ (a2 (j - d) (i - d) (fun z => k (by rw [z, zero_div])))
        rwa [show j - d + d = j by omega, show i - d + d = i by omega] at this
      · rw [ite_eq_right h2] at k
        exact absurd rfl k
    · rw [ite_eq_right h] at k
      exact absurd (coeff_zero _) k
  · have xc : Continuous fun y : ℝ => y ^ n := Real.continuous_rpow_const hn.le
    have wc : Continuous fun y : ℝ => y ^ (d - 1) * (y ^ n) ^ d := (continuous_pow _).mul (xc.pow d)
    have pc : ∀ j, Continuous fun y : ℝ => y ^ j * (P j).eval (y ^ n) := fun j =>
      (continuous_pow j).mul ((P j).continuous.comp xc)
    obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun y => (dD : ℝ) * f y -
      ∑ j ∈ Finset.range jJ, y ^ j * (P j).eval (y ^ n) := ⟨_, rfl⟩
    have sc : Continuous fun y : ℝ => ∑ j ∈ Finset.range jJ, y ^ j * (P j).eval (y ^ n) :=
      continuous_finsetSum _ fun j _ => pc j
    have Fc : Continuous F := by
      rw [hF]
      exact (continuous_const.mul hf).sub sc
    have ii : ∀ {h : ℝ → ℝ}, Continuous h → IntervalIntegrable h volume 0 s := fun h => h.intervalIntegrable _ _
    have split : (dD : ℝ) * ∫ y in (0 : ℝ)..s, y ^ (d - 1) * (y ^ n) ^ d * f y =
        ∑ j ∈ Finset.range jJ, s ^ (j + d) * (prP n d j (P j)).eval (s ^ n) +
        ∫ y in (0 : ℝ)..s, y ^ (d - 1) * (y ^ n) ^ d * F y := by
      rw [← intervalIntegral.integral_const_mul]
      have : ∀ y : ℝ, (dD : ℝ) * (y ^ (d - 1) * (y ^ n) ^ d * f y) =
          ∑ j ∈ Finset.range jJ, y ^ (d - 1) * (y ^ n) ^ d * (y ^ j * (P j).eval (y ^ n)) +
          y ^ (d - 1) * (y ^ n) ^ d * F y := by
        intro y
        rw [hF, ← Finset.mul_sum]
        ring
      simp only [this]
      have c1 : ∀ j, Continuous fun y : ℝ => y ^ (d - 1) * (y ^ n) ^ d * (y ^ j * (P j).eval (y ^ n)) :=
        fun j => wc.mul (pc j)
      have c2 : Continuous fun y : ℝ => ∑ j ∈ Finset.range jJ,
          y ^ (d - 1) * (y ^ n) ^ d * (y ^ j * (P j).eval (y ^ n)) := continuous_finsetSum _ fun j _ => c1 j
      have c3 : Continuous fun y : ℝ => y ^ (d - 1) * (y ^ n) ^ d * F y := wc.mul Fc
      rw [intervalIntegral.integral_add (ii c2) (ii c3),
        intervalIntegral.integral_finsetSum fun j _ => ii (c1 j)]
      exact congrArg (fun x : ℝ => x + _) (Finset.sum_congr rfl fun j _ => prP_int hn d j hd (P j) s0)
    have rem : |∫ y in (0 : ℝ)..s, y ^ (d - 1) * (y ^ n) ^ d * F y| ≤ a.ep * s ^ jJ := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
        (f := fun y => y ^ (d - 1) * (y ^ n) ^ d * F y) (C := a.ep * s ^ jJ) (fun y hy => by
          rw [Set.uIoc_of_le s0] at hy
          have y0 : 0 ≤ y := hy.1.le
          have y1 : y ≤ 1 := hy.2.trans s1
          have r1 : 0 ≤ y ^ n := Real.rpow_nonneg y0 n
          have r2 : y ^ n ≤ 1 := Real.rpow_le_one y0 y1 hn.le
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg y0 _) (pow_nonneg r1 _))]
          have b1 : y ^ (d - 1) * (y ^ n) ^ d ≤ 1 :=
            (mul_le_of_le_one_left (pow_nonneg r1 _) (pow_le_one₀ y0 y1)).trans (pow_le_one₀ r1 r2)
          refine (mul_le_of_le_one_left (abs_nonneg _) b1).trans ?_
          rw [hF]
          exact (a3 y y0 y1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ y0 hy.2 _) (Nat.cast_nonneg _)))
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg s0] at this
      exact this.trans (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg s0 _)) s1)
    -- the rows that stay and the rows that do not
    have sp : ∑ j ∈ Finset.range jJ, s ^ (j + d) * (prP n d j (P j)).eval (s ^ n) =
        ∑ j ∈ Finset.range (jJ - d), s ^ (j + d) * (prP n d j (P j)).eval (s ^ n) +
        ∑ k ∈ Finset.range d, s ^ (jJ - d + k + d) * (prP n d (jJ - d + k) (P (jJ - d + k))).eval (s ^ n) := by
      rw [← Finset.sum_range_add, show jJ - d + d = jJ by omega]
    have sq : ∑ j ∈ Finset.range jJ, s ^ j * (if d ≤ j ∧ j < jJ then prP n d (j - d) (P (j - d)) else 0).eval (s ^ n) =
        ∑ j ∈ Finset.range (jJ - d), s ^ (j + d) * (prP n d j (P j)).eval (s ^ n) := by
      have := Finset.sum_range_add (fun j => s ^ j *
        (if d ≤ j ∧ j < jJ then prP n d (j - d) (P (j - d)) else 0).eval (s ^ n)) d (jJ - d)
      rw [show d + (jJ - d) = jJ by omega] at this
      rw [this, Finset.sum_eq_zero, _root_.zero_add]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.1 hj
        rw [ite_eq_left (by omega), show d + j - d = j by omega, add_comm d j]
      · intro j hj
        have := Finset.mem_range.1 hj
        rw [ite_eq_right (by omega), eval_zero, mul_zero]
    have hi : |∑ k ∈ Finset.range d, s ^ (jJ - d + k + d) *
        (prP n d (jJ - d + k) (P (jJ - d + k))).eval (s ^ n)| ≤ szR (L.drop (jJ - d)) * s ^ jJ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun k => ((rget (L.drop (jJ - d)) k).sz : ℝ) * s ^ jJ) fun k hk => ?_).trans ?_
      · rw [abs_mul, abs_of_nonneg (pow_nonneg s0 _), rget_drop, mul_comm]
        exact mul_le_mul ((term_le hn s0 s1).trans (Has.sz hv (H _)))
          (pow_le_pow_of_le_one s0 s1 (by omega)) (pow_nonneg s0 _) (Nat.cast_nonneg _)
      · rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (szR_real _ _) (pow_nonneg s0 _)
    show |(dD : ℝ) * (∫ y in (0 : ℝ)..s, y ^ (d - 1) * (y ^ n) ^ d * f y) - ∑ j ∈ Finset.range jJ, s ^ j *
      (if d ≤ j ∧ j < jJ then prP n d (j - d) (P (j - d)) else 0).eval (s ^ n)| ≤ _
    rw [split, sq, sp, E, add_assoc, add_sub_cancel_left]
    refine (abs_add_le _ _).trans ((add_le_add hi rem).trans (le_of_eq ?_))
    push_cast
    ring

/-! ### The value at s = 1 -/

theorem sumW_ev (v : ℝ) : ∀ l : List V4, ev4 v (sumW l) = eL 1 v l
  | [] => by simp [sumW, eL, ev4, V4.z]
  | w :: l => by rw [sumW, ev4_add, sumW_ev v l, eL, one_mul]

theorem sumR_ev (hv : |v| ≤ 1) : ∀ (l : List Row) (P : ℕ → ℝ[X]) (M : ℕ → ℕ),
    (∀ j, (rget l j).Has X (C v) l1 (M j) (P j)) →
    |∑ j ∈ Finset.range l.length, (P j).eval 1 - ev4 v (sumR l).1| ≤ (sumR l).2
  | [], P, M, h => by simp [sumR, ev4, V4.z]
  | r :: l, P, M, h => by
      have ih := sumR_ev hv l (fun j => P (j + 1)) (fun j => M (j + 1)) fun j => h (j + 1)
      have h0 : r.Has X (C v) l1 (M 0) (P 0) := h 0
      have k := (eval_le (P 0 - eL X (C v) r.F) (x := 1) (by simp)).trans h0.h
      rw [eval_sub, eval_eL, ← sumW_ev] at k
      rw [List.length_cons, Finset.sum_range_succ', sumR, ev4_add]
      rw [show ∑ j ∈ Finset.range l.length, (P (j + 1)).eval 1 + (P 0).eval 1 -
        (ev4 v (sumW r.F) + ev4 v (sumR l).1) = ((P 0).eval 1 - ev4 v (sumW r.F)) +
        (∑ j ∈ Finset.range l.length, (P (j + 1)).eval 1 - ev4 v (sumR l).1) by ring]
      refine (abs_add_le _ _).trans ((add_le_add k ih).trans (le_of_eq ?_))
      push_cast
      rfl

theorem Nm.Is.at1 (hv : |v| ≤ 1) {a : Nm} (ha : a.Is n v S f) : a.at1.Is v (f 1) := fun q => by
  obtain ⟨l, P, a1, a2, a3⟩ := ha q
  have h := a3 1 zero_le_one le_rfl
  have k := sumR_ev hv a.rs P _ a1
  have e : ∑ j ∈ Finset.range jJ, (1 : ℝ) ^ j * (P j).eval ((1 : ℝ) ^ n) =
      ∑ j ∈ Finset.range a.rs.length, (P j).eval 1 := by
    simp only [one_pow, Real.one_rpow, one_mul]
    refine (Finset.sum_subset (Finset.range_subset_range.2 l) fun i _ hi => ?_).symm
    rw [Has.gone hv (a1 i) (by simpa using hi), eval_zero]
  rw [e, one_pow, mul_one] at h
  refine has_one ?_
  have := (abs_add_le _ _).trans (add_le_add h k)
  rw [sub_add_sub_cancel] at this
  refine this.trans (le_of_eq ?_)
  push_cast
  ring

/-! ### Exponentials -/

theorem rget_expR (sg : ℤ) : ∀ (k j0 : ℕ) (a : ℤ) (b j : ℕ), j < k → ∃ (a' : ℤ) (b' : ℕ),
    rget (expR sg k j0 a b) j = row1 ⟨a' * dD / b', 0, 0, 0⟩ 1 ∧
      (0 < b → 0 < b') ∧ ((0 < b) → (a' : ℝ) / b' = a / b * ((sg * 5 / 2 : ℝ) ^ j * (j0.factorial / (j0 + j).factorial)))
  | 0, _, _, _, _, h => absurd h (by simp)
  | k + 1, j0, a, b, 0, _ => ⟨a, b, rfl, id, fun h => by
      have : ((j0.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast j0.factorial_ne_zero
      simp [this]⟩
  | k + 1, j0, a, b, j + 1, h => by
      obtain ⟨a', b', e1, e2, e3⟩ := rget_expR sg k (j0 + 1) (a * sg * 5) (b * (2 * (j0 + 1))) j (by omega)
      refine ⟨a', b', e1, fun h => e2 (by positivity), fun h => ?_⟩
      rw [e3 (by positivity)]
      have b0 : (b : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      have f0 : (((j0 + 1 + j).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      rw [show j0 + (j + 1) = j0 + 1 + j by ring, Nat.factorial_succ]
      push_cast
      field_simp
      ring

theorem len_expR (sg : ℤ) : ∀ (k j0 : ℕ) (a : ℤ) (b : ℕ), (expR sg k j0 a b).length = k
  | 0, _, _, _ => rfl
  | k + 1, j0, a, b => by simp [expR, len_expR sg k]

theorem Nm.is_exp (hv : |v| ≤ 1) (hn : 0 < n) {sg : ℤ} (hs : |(sg : ℝ)| = 1) (h0 : ∀ j, S j 0) :
    (Nm.exp sg).Is n v S fun s => Real.exp (sg * 5 / 2 * s) := fun _ => by
  refine ⟨(len_expR sg jJ 0 1 1).le, fun j => if j < jJ then C ((dD : ℝ) * ((sg * 5 / 2 : ℝ) ^ j / j.factorial)) else 0,
    fun j => ?_, fun j i c => ?_, fun s s0 s1 => ?_⟩
  · show (rget (expR sg jJ 0 1 1) j).Has X (C v) l1 (j + 1) _
    beta_reduce
    by_cases h : j < jJ
    · obtain ⟨a', b', e1, e2, e3⟩ := rget_expR sg jJ 0 1 1 j h
      have b0 := e2 one_pos
      have e3' := e3 one_pos
      rw [e1, ite_eq_left h]
      refine Row.Has.mono (Row.Has.poly (has_one ?_)) (by omega)
      have f := fl1 (a' * dD) (k := (b' : ℤ)) (by exact_mod_cast b0.ne')
      have e4 : (dD : ℝ) * ((sg * 5 / 2 : ℝ) ^ j / j.factorial) = ((a' * dD : ℤ) : ℝ) / ((b' : ℤ) : ℝ) := by
        rw [Int.cast_one, Nat.cast_one, div_one, one_mul, Nat.factorial_zero, Nat.cast_one,
          _root_.zero_add] at e3'
        rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
        linear_combination (-(dD : ℝ)) * e3'
      rw [e4]
      have e5 : ev4 v ⟨a' * dD / b', 0, 0, 0⟩ = ((a' * dD / b' : ℤ) : ℝ) := by simp [ev4]
      rw [e5]
      simpa using f
    · rw [ite_eq_right h, rget_ge _ _ (by rw [len_expR]; omega)]
      exact Row.Has.zero (size_poly hv) _
  · beta_reduce at c
    by_cases h : j < jJ
    · rw [ite_eq_left h] at c
      cases i with
      | zero => exact h0 j
      | succ i => exact absurd coeff_C_succ c
    · rw [ite_eq_right h] at c
      exact absurd (coeff_zero _) c
  · obtain ⟨x, hx⟩ : ∃ x : ℝ, x = sg * 5 / 2 * s := ⟨_, rfl⟩
    have xa : |x| = 5 / 2 * s := by
      rw [hx, abs_mul, abs_div, abs_mul, hs, abs_of_nonneg s0]
      norm_num
    have b := Complex.exp_bound' (x := (x : ℂ)) (n := jJ) (by
      rw [Complex.norm_real, Real.norm_eq_abs, xa]
      unfold jJ
      rw [div_le_iff₀ (by norm_num)]
      push_cast
      linarith)
    have e : Complex.exp (x : ℂ) - ∑ m ∈ Finset.range jJ, (x : ℂ) ^ m / (m.factorial : ℂ) =
        ((Real.exp x - ∑ m ∈ Finset.range jJ, x ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, xa] at b
    have e2 : (dD : ℝ) * Real.exp (sg * 5 / 2 * s) - ∑ j ∈ Finset.range jJ, s ^ j *
        (if j < jJ then C ((dD : ℝ) * ((sg * 5 / 2 : ℝ) ^ j / j.factorial)) else 0).eval (s ^ n) =
        (dD : ℝ) * (Real.exp x - ∑ m ∈ Finset.range jJ, x ^ m / (m.factorial : ℝ)) := by
      rw [mul_sub, Finset.mul_sum, ← hx]
      refine congrArg (fun y : ℝ => (dD : ℝ) * Real.exp x - y) (Finset.sum_congr rfl fun j hj => ?_)
      rw [ite_eq_left (Finset.mem_range.1 hj), eval_C, hx, mul_pow]
      ring
    rw [e2, abs_mul, abs_of_pos d_pos]
    refine (mul_le_mul_of_nonneg_left b d_pos.le).trans ?_
    rw [mul_pow]
    show _ ≤ ((1 : ℕ) : ℝ) * s ^ jJ
    have : (dD : ℝ) * ((5 / 2 : ℝ) ^ jJ / (jJ.factorial : ℝ) * 2) ≤ 1 := by
      unfold dD jJ
      norm_num [Nat.factorial]
    have h2 := mul_le_mul_of_nonneg_right this (pow_nonneg s0 jJ)
    push_cast
    refine le_trans (le_of_eq ?_) h2
    ring

end FHTZeros.TM
