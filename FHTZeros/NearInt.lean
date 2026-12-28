import FHTZeros.NearModel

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

/-! ### Division of a word by an affine function -/

theorem V4.dv_err (hv : |v| ≤ 1) (k A B : ℤ) (w : V4) :
    |(k : ℝ) * ev4 v w - (A + B * v) * ev4 v (w.dv k A B).1| ≤ ((w.dv k A B).2 : ℕ) := by
  unfold V4.dv
  dsimp only
  obtain ⟨a, ha⟩ : ∃ a, a = k * w.a / A := ⟨_, rfl⟩
  rw [← ha]
  obtain ⟨b, hb⟩ : ∃ b, b = (k * w.b - B * a) / A := ⟨_, rfl⟩
  rw [← hb]
  obtain ⟨c, hc⟩ : ∃ c, c = (k * w.c - B * b) / A := ⟨_, rfl⟩
  rw [← hc]
  obtain ⟨d, hd⟩ : ∃ d, d = (k * w.d - B * c) / A := ⟨_, rfl⟩
  rw [← hd]
  have m : ∀ (x y p q : ℝ), |x| ≤ p → |y| ≤ q → |x + v * y| ≤ p + q := by
    intro x y p q hx hy
    refine (abs_add_le _ _).trans (add_le_add hx ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans hy
  have c' : ∀ z : ℤ, |((z : ℤ) : ℝ)| ≤ ((z.natAbs : ℕ) : ℝ) := fun z => by rw [Nat.cast_natAbs, Int.cast_abs]
  have e : (k : ℝ) * ev4 v w - (A + B * v) * ev4 v ⟨a, b, c, d⟩ =
      ((k * w.a - A * a : ℤ) : ℝ) + v * (((k * w.b - B * a - A * b : ℤ) : ℝ) +
        v * (((k * w.c - B * b - A * c : ℤ) : ℝ) + v * (((k * w.d - B * c - A * d : ℤ) : ℝ) +
          v * ((-(B * d) : ℤ) : ℝ)))) := by
    unfold ev4
    push_cast
    ring
  rw [e]
  refine (m _ _ _ _ (c' _) (m _ _ _ _ (c' _) (m _ _ _ _ (c' _) (m _ _ _ _ (c' _) (c' _))))).trans
    (le_of_eq ?_)
  rw [Int.natAbs_neg]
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

theorem mkF_ok (l : List V4) (e M : ℕ) (h : l.length ≤ M) : (mkF l e).Ok M := ⟨rfl, le_rfl, h⟩

theorem len_prW (p : Pl) (jd : ℕ) : ∀ (l : List V4) (md : ℕ), (prW p jd md l).1.length = l.length
  | [], _ => rfl
  | w :: l, md => by simp [prW, len_prW p jd l]

/-- The words of the integral: each coefficient is divided by its exponent. -/
theorem prW_err (hv : |v| ≤ 1) (hn : 0 < n) {p : Pl} (hp : p.At n v) (hR : 0 < p.R) (jd : ℕ)
    (hj : 0 < jd) : ∀ (l : List V4) (md : ℕ) (K : ℕ), l.length ≤ K →
    ∑ i ∈ Finset.range K, |ev4 v (l.getD i V4.z) / ((jd : ℝ) + ((md + i : ℕ) : ℝ) * n) -
      ev4 v ((prW p jd md l).1.getD i V4.z)| ≤ ((prW p jd md l).2 : ℕ) / ((p.R : ℝ) * jd)
  | [], md, K, _ => by simp [prW, ev4, V4.z]
  | w :: l, md, 0, h => absurd h (by simp)
  | w :: l, md, K + 1, h => by
      have ih := prW_err hv hn hp hR jd hj l (md + 1) K (by simpa using h)
      have R0 : (0 : ℝ) < p.R := by exact_mod_cast hR
      have j0 : (0 : ℝ) < jd := by exact_mod_cast hj
      have m0 : (0 : ℝ) ≤ md := Nat.cast_nonneg _
      rw [Finset.sum_range_succ']
      simp only [prW, List.getD_cons_zero, List.getD_cons_succ]
      have e1 : ∀ i : ℕ, ((md + (i + 1) : ℕ) : ℝ) = ((md + 1 + i : ℕ) : ℝ) := fun i => by push_cast; ring
      simp only [e1]
      have dv := V4.dv_err hv p.R (jd * p.R + md * p.N0) (md * p.W) w
      obtain ⟨q, hq⟩ : ∃ q, q = w.dv p.R (jd * p.R + md * p.N0) (md * p.W) := ⟨_, rfl⟩
      rw [← hq] at dv ⊢
      have den : ((jd * p.R + md * p.N0 : ℤ) : ℝ) + ((md * p.W : ℤ) : ℝ) * v = p.R * (jd + md * n) := by
        have : (p.R : ℝ) * n = p.N0 + p.W * v := hp
        push_cast
        linear_combination (-(md : ℝ)) * this
      rw [den] at dv
      have pos : 0 < (jd : ℝ) + md * n := by positivity
      have first : |ev4 v w / ((jd : ℝ) + ((md + 0 : ℕ) : ℝ) * n) - ev4 v q.1| ≤ (q.2 : ℕ) / ((p.R : ℝ) * jd) := by
        rw [_root_.add_zero]
        have e2 : ev4 v w / ((jd : ℝ) + md * n) - ev4 v q.1 =
            ((p.R : ℝ) * ev4 v w - p.R * (jd + md * n) * ev4 v q.1) / (p.R * (jd + md * n)) := by
          field_simp
        rw [e2, abs_div, abs_of_pos (mul_pos R0 pos)]
        refine div_le_div₀ (Nat.cast_nonneg _) (by simpa using dv) (mul_pos R0 j0) ?_
        exact mul_le_mul_of_nonneg_left (by nlinarith) R0.le
      refine (add_le_add ih first).trans (le_of_eq ?_)
      push_cast
      ring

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

theorem prP_row (hv : |v| ≤ 1) (hn : 0 < n) {p : Pl} (hp : p.At n v) (hR : 0 < p.R) (d j : ℕ)
    (hd : 0 < d) {r : Row} {P : ℝ[X]} (h : r.Has X (C v) l1 (j + 1) P) :
    (mkF (zrs d (prW p (j + d) d r.F).1) (((prW p (j + d) d r.F).2 + p.R * r.e) / (p.R * (j + d)) + 1)).Has
      X (C v) l1 (j + d + 1) (prP n d j P) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = prW p (j + d) d r.F := ⟨_, rfl⟩
  have lQ : Q.1.length = r.F.length := by rw [hQ, len_prW]
  have er := prW_err hv hn hp hR (j + d) (by omega) r.F d
  rw [← hQ] at er ⊢
  refine ⟨mkF_ok _ _ _ (by rw [len_zrs, lQ]; have := h.ok.l; omega), ?_⟩
  show l1 (prP n d j P - eL X (C v) (zrs d Q.1)) ≤ _
  obtain ⟨K, hK⟩ : ∃ K, K = max P.natDegree r.F.length + 1 := ⟨_, rfl⟩
  have R0 : (0 : ℝ) < p.R := by exact_mod_cast hR
  have j0 : (0 : ℝ) < ((j + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j + d)
  have co : ∀ i, (prP n d j P - eL X (C v) (zrs d Q.1)).coeff i = if d ≤ i then
      P.coeff (i - d) / (((j + d : ℕ) : ℝ) + (i : ℝ) * n) - ev4 v (Q.1.getD (i - d) V4.z) else 0 := by
    intro i
    rw [coeff_sub, prP_coeff, eL_zrs, coeff_X_pow_mul', coeff_eL]
    by_cases h : d ≤ i <;> simp [h]
  have deg : (prP n d j P - eL X (C v) (zrs d Q.1)).natDegree < d + K := by
    rw [Nat.lt_iff_add_one_le, show d + K = d + max P.natDegree r.F.length + 1 by omega]
    refine Nat.succ_le_succ (natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_)
    rw [co, ite_eq_left (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
      List.getD_eq_default _ _ (by omega)]
    simp [ev4, V4.z]
  rw [l1_eq deg, Finset.sum_range_add]
  have z : ∑ x ∈ Finset.range d, |(prP n d j P - eL X (C v) (zrs d Q.1)).coeff x| = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [co, ite_eq_right (by omega), abs_zero]
  rw [z, _root_.zero_add]
  have b1 := er K (by omega)
  have b2 : ∑ i ∈ Finset.range K, |P.coeff i - ev4 v (r.F.getD i V4.z)| ≤ r.e := by
    have h2 := h.h
    rw [l1_eq (M := K)] at h2
    · simpa only [coeff_sub, coeff_eL] using h2
    · rw [hK]
      refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_)
      rw [coeff_sub, coeff_eL, coeff_eq_zero_of_natDegree_lt (by omega), List.getD_eq_default _ _ (by omega)]
      simp [ev4, V4.z]
  have key : ∀ i ∈ Finset.range K, |(prP n d j P - eL X (C v) (zrs d Q.1)).coeff (d + i)| ≤
      |P.coeff i - ev4 v (r.F.getD i V4.z)| / ((j + d : ℕ) : ℝ) +
      |ev4 v (r.F.getD i V4.z) / (((j + d : ℕ) : ℝ) + ((d + i : ℕ) : ℝ) * n) - ev4 v (Q.1.getD i V4.z)| := by
    intro i _
    rw [co, ite_eq_left (by omega), show d + i - d = i by omega]
    have pos : 0 < ((j + d : ℕ) : ℝ) + ((d + i : ℕ) : ℝ) * n := by positivity
    have e : P.coeff i / (((j + d : ℕ) : ℝ) + ((d + i : ℕ) : ℝ) * n) - ev4 v (Q.1.getD i V4.z) =
        (P.coeff i - ev4 v (r.F.getD i V4.z)) / (((j + d : ℕ) : ℝ) + ((d + i : ℕ) : ℝ) * n) +
        (ev4 v (r.F.getD i V4.z) / (((j + d : ℕ) : ℝ) + ((d + i : ℕ) : ℝ) * n) - ev4 v (Q.1.getD i V4.z)) := by
      rw [sub_div]
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_div, abs_of_pos pos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) j0 (le_add_of_nonneg_right (by positivity))
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div]
  have t := add_le_add (div_le_div_of_nonneg_right b2 j0.le) b1
  refine t.trans ?_
  show _ ≤ (((Q.2 + p.R * r.e) / (p.R * (j + d)) + 1 : ℕ) : ℝ)
  have q0 : 0 < p.R * (j + d) := Nat.mul_pos hR (by omega)
  have fl : Q.2 + p.R * r.e < (Q.2 + p.R * r.e) / (p.R * (j + d)) * (p.R * (j + d)) + p.R * (j + d) :=
    Nat.lt_div_mul_add q0
  have fl2 : ((Q.2 + p.R * r.e : ℕ) : ℝ) ≤ (((Q.2 + p.R * r.e) / (p.R * (j + d)) + 1 : ℕ) : ℝ) * (p.R * (j + d) : ℕ) := by
    have : Q.2 + p.R * r.e ≤ ((Q.2 + p.R * r.e) / (p.R * (j + d)) + 1) * (p.R * (j + d)) := by
      rw [add_mul, one_mul]
      exact fl.le
    exact_mod_cast this
  have e3 : (r.e : ℝ) / ((j + d : ℕ) : ℝ) + (Q.2 : ℕ) / ((p.R : ℝ) * ((j + d : ℕ) : ℝ)) =
      ((Q.2 + p.R * r.e : ℕ) : ℝ) / ((p.R * (j + d) : ℕ) : ℝ) := by
    push_cast
    push_cast at j0
    field_simp
    ring
  rw [e3, div_le_iff₀ (by exact_mod_cast q0)]
  exact fl2

theorem rget_prR (p : Pl) (d : ℕ) : ∀ (l : List Row) (j0 j : ℕ), j < l.length → rget (prR p d j0 l) j =
    mkF (zrs d (prW p (j0 + j + d) d (rget l j).F).1)
      (((prW p (j0 + j + d) d (rget l j).F).2 + p.R * (rget l j).e) / (p.R * (j0 + j + d)) + 1)
  | [], _, _, h => absurd h (by simp)
  | r :: l, j0, 0, _ => rfl
  | r :: l, j0, j + 1, h => by
      have := rget_prR p d l (j0 + 1) j (by simpa using h)
      rw [prR, rget, this, show j0 + 1 + j = j0 + (j + 1) by ring]
      rfl

theorem len_prR (p : Pl) (d : ℕ) : ∀ (l : List Row) (j0 : ℕ), (prR p d j0 l).length = l.length
  | [], _ => rfl
  | r :: l, j0 => by simp [prR, len_prR p d l]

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
  have q' : (a.g = true ∧ 0 < d) ∧ 0 < p.R := by simpa [Nm.pr, Nat.blt_eq] using q
  obtain ⟨l, P, a1, a2, a3⟩ := ha q'.1.1
  have hd := q'.1.2
  have hR := q'.2
  obtain ⟨L, hL⟩ : ∃ L, L = prR p d 0 a.rs := ⟨_, rfl⟩
  have lL : L.length = a.rs.length := by rw [hL, len_prR]
  have T : (a.pr p d).rs = zrR d (L.take (jJ - d)) := by rw [hL]; rfl
  have E : (a.pr p d).ep = a.ep + szR (L.drop (jJ - d)) := by rw [hL]; rfl
  have H : ∀ j, (rget L j).Has X (C v) l1 (j + d + 1) (prP n d j (P j)) := by
    intro j
    by_cases h : j < a.rs.length
    · have := prP_row hv hn hp hR d j hd (a1 j)
      rw [hL, rget_prR _ _ _ _ _ h]
      simpa only [_root_.zero_add] using this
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
      congr 1
      exact Finset.sum_congr rfl fun j _ => prP_int hn d j hd (P j) s0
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
      (0 < b → 0 < b') ∧ ((0 < b) → (a' : ℝ) / b' = a / b * ((sg * 3 / 2 : ℝ) ^ j * (j0.factorial / (j0 + j).factorial)))
  | 0, _, _, _, _, h => absurd h (by simp)
  | k + 1, j0, a, b, 0, _ => ⟨a, b, rfl, id, fun h => by
      have : ((j0.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast j0.factorial_ne_zero
      simp [this]⟩
  | k + 1, j0, a, b, j + 1, h => by
      obtain ⟨a', b', e1, e2, e3⟩ := rget_expR sg k (j0 + 1) (a * sg * 3) (b * (2 * (j0 + 1))) j (by omega)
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
    (Nm.exp sg).Is n v S fun s => Real.exp (sg * 3 / 2 * s) := fun _ => by
  refine ⟨(len_expR sg jJ 0 1 1).le, fun j => if j < jJ then C ((dD : ℝ) * ((sg * 3 / 2 : ℝ) ^ j / j.factorial)) else 0,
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
      have e4 : (dD : ℝ) * ((sg * 3 / 2 : ℝ) ^ j / j.factorial) = ((a' * dD : ℤ) : ℝ) / ((b' : ℤ) : ℝ) := by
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
  · obtain ⟨x, hx⟩ : ∃ x : ℝ, x = sg * 3 / 2 * s := ⟨_, rfl⟩
    have xa : |x| = 3 / 2 * s := by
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
    have e2 : (dD : ℝ) * Real.exp (sg * 3 / 2 * s) - ∑ j ∈ Finset.range jJ, s ^ j *
        (if j < jJ then C ((dD : ℝ) * ((sg * 3 / 2 : ℝ) ^ j / j.factorial)) else 0).eval (s ^ n) =
        (dD : ℝ) * (Real.exp x - ∑ m ∈ Finset.range jJ, x ^ m / (m.factorial : ℝ)) := by
      rw [mul_sub, Finset.mul_sum, ← hx]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ite_eq_left (Finset.mem_range.1 hj), eval_C, hx, mul_pow]
      ring
    rw [e2, abs_mul, abs_of_pos d_pos]
    refine (mul_le_mul_of_nonneg_left b d_pos.le).trans ?_
    rw [mul_pow]
    show _ ≤ ((1 : ℕ) : ℝ) * s ^ jJ
    have : (dD : ℝ) * ((3 / 2 : ℝ) ^ jJ / (jJ.factorial : ℝ) * 2) ≤ 1 := by
      unfold dD jJ
      norm_num [Nat.factorial]
    have h2 := mul_le_mul_of_nonneg_right this (pow_nonneg s0 jJ)
    push_cast
    refine le_trans (le_of_eq ?_) h2
    ring

end FHTZeros.TM
