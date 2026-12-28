import FHTZeros.Words
import FHTZeros.Conv

/-!
# The series at the bang are correct

`Nm.Is n v S m f`: for 0 ≤ s ≤ 1 the function f is Σ_j s^j p_j(s^n) up to `ep` s^J. The polynomials
p_j are exact; the rows of the program are close to them. Only words with S j i occur.
-/

namespace FHTZeros.TM
open Polynomial MeasureTheory
set_option linter.unusedVariables false

def Nm.Is (n v : ℝ) (S : ℕ → ℕ → Prop) (m : Nm) (f : ℝ → ℝ) : Prop :=
  m.g = true → m.rs.length ≤ jJ ∧ ∃ p : ℕ → ℝ[X],
    (∀ j, (rget m.rs j).Has X (C v) l1 (j + 1) (p j)) ∧
    (∀ j i, (p j).coeff i ≠ 0 → S j i) ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      |(dD : ℝ) * f s - ∑ j ∈ Finset.range jJ, s ^ j * (p j).eval (s ^ n)| ≤ m.ep * s ^ jJ

variable {n v : ℝ} {S S' S'' : ℕ → ℕ → Prop} {f g : ℝ → ℝ}

theorem Nm.Is.congr {m : Nm} (h : m.Is n v S f) (e : ∀ s, 0 ≤ s → s ≤ 1 → f s = g s) :
    m.Is n v S g := fun q => by
  obtain ⟨l, p, a, b, c⟩ := h q
  refine ⟨l, p, a, b, fun s s0 s1 => ?_⟩
  rw [← e s s0 s1]
  exact c s s0 s1

theorem Nm.Is.mono {m : Nm} (h : m.Is n v S f) (e : ∀ j i, S j i → S' j i) : m.Is n v S' f :=
  fun q => by
    obtain ⟨l, p, a, b, c⟩ := h q
    exact ⟨l, p, a, fun j i k => e j i (b j i k), c⟩

/-! ### Rows of lists -/

theorem Row.add_zero (r : Row) : r.add Row.zero = r := by
  obtain ⟨P, F, k, e⟩ := r
  cases F <;> simp [Row.add, Row.zero, ad4]

theorem Row.zero_add (r : Row) : Row.zero.add r = r := by
  obtain ⟨P, F, k, e⟩ := r
  simp [Row.add, Row.zero, ad4]

theorem rget_adR : ∀ (a b : List Row) (j : ℕ), rget (adR a b) j = (rget a j).add (rget b j)
  | [], l, j => by simp [adR, rget, Row.zero_add]
  | p :: k, [], j => by simp [adR, rget, Row.add_zero]
  | p :: k, q :: l, 0 => rfl
  | p :: k, q :: l, j + 1 => rget_adR k l j

theorem len_adR : ∀ a b : List Row, (adR a b).length = max a.length b.length
  | [], l => by simp [adR]
  | p :: k, [] => by simp [adR]
  | p :: k, q :: l => by
      simp only [adR, List.length_cons, len_adR k l]
      omega

theorem rget_map (k : ℤ) : ∀ (a : List Row) (j : ℕ), rget (a.map (Row.sm k)) j = (rget a j).sm k
  | [], j => by simp [rget, Row.zero, Row.sm]
  | p :: l, 0 => rfl
  | p :: l, j + 1 => rget_map k l j

theorem rget_drop : ∀ (l : List Row) (m k : ℕ), rget (l.drop m) k = rget l (m + k)
  | [], m, k => by simp [rget]
  | a :: l, 0, k => by simp
  | a :: l, m + 1, k => by
      rw [List.drop_succ_cons, rget_drop l m k, show m + 1 + k = m + k + 1 by ring]
      rfl

theorem rget_take : ∀ (l : List Row) (m k : ℕ), k < m → rget (l.take m) k = rget l k
  | [], m, k, _ => by simp
  | a :: l, 0, k, h => absurd h (by simp)
  | a :: l, m + 1, 0, _ => rfl
  | a :: l, m + 1, k + 1, h => rget_take l m k (by omega)

theorem szR_real (l : List Row) (K : ℕ) : ∑ k ∈ Finset.range K, ((rget l k).sz : ℝ) ≤ szR l := by
  exact_mod_cast szR_ge l K

theorem Has.sz {r : Row} {M : ℕ} {p : ℝ[X]} (hv : |v| ≤ 1) (h : r.Has X (C v) l1 M p) :
    l1 p ≤ r.sz := by
  have := h.size (size_poly hv)
  unfold Row.sz
  push_cast
  exact this

theorem l1_eq_zero {p : ℝ[X]} (h : l1 p ≤ 0) : p = 0 := by
  ext i
  have a := l1_eq (p := p) (M := p.natDegree + i + 1) (by omega)
  have b := Finset.single_le_sum (f := fun i => |p.coeff i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega : i < p.natDegree + i + 1))
  have c : |p.coeff i| ≤ 0 := by
    refine b.trans ?_
    rw [← a]
    exact h
  rw [abs_nonpos_iff.1 c, coeff_zero]

theorem Has.gone {l : List Row} {j M : ℕ} {p : ℝ[X]} (hv : |v| ≤ 1)
    (h : (rget l j).Has X (C v) l1 M p) (hj : l.length ≤ j) : p = 0 := by
  rw [rget_ge l j hj] at h
  exact l1_eq_zero ((Has.sz hv h).trans (by simp [Row.sz, Row.zero]))

theorem term_le {p : ℝ[X]} {s : ℝ} (hn : 0 < n) (s0 : 0 ≤ s) (s1 : s ≤ 1) : |p.eval (s ^ n)| ≤ l1 p :=
  eval_le p (by
    rw [abs_of_nonneg (Real.rpow_nonneg s0 n)]
    exact Real.rpow_le_one s0 s1 hn.le)

/-! ### Linear operations -/

theorem Nm.Is.add (hv : |v| ≤ 1) {a b : Nm} (ha : a.Is n v S f) (hb : b.Is n v S g) :
    (a.add b).Is n v S fun s => f s + g s := fun q => by
  have q' : a.g = true ∧ b.g = true := by simpa [Nm.add] using q
  obtain ⟨l, p, a1, a2, a3⟩ := ha q'.1
  obtain ⟨l', p', b1, b2, b3⟩ := hb q'.2
  refine ⟨?_, fun j => p j + p' j, fun j => ?_, fun j i k => ?_, fun s s0 s1 => ?_⟩
  · show (adR a.rs b.rs).length ≤ jJ
    rw [len_adR]
    exact max_le l l'
  · show (rget (adR a.rs b.rs) j).Has X (C v) l1 (j + 1) _
    rw [rget_adR]
    exact (a1 j).add (size_poly hv) (b1 j)
  · by_cases c : (p j).coeff i = 0
    · refine b2 j i fun d => k ?_
      rw [coeff_add, c, d, _root_.add_zero]
    · exact a2 j i c
  · have e : (dD : ℝ) * (f s + g s) - ∑ j ∈ Finset.range jJ, s ^ j * (p j + p' j).eval (s ^ n) =
        ((dD : ℝ) * f s - ∑ j ∈ Finset.range jJ, s ^ j * (p j).eval (s ^ n)) +
        ((dD : ℝ) * g s - ∑ j ∈ Finset.range jJ, s ^ j * (p' j).eval (s ^ n)) := by
      simp only [eval_add, mul_add, Finset.sum_add_distrib]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (a3 s s0 s1) (b3 s s0 s1)).trans (le_of_eq ?_))
    show _ = ((a.ep + b.ep : ℕ) : ℝ) * s ^ jJ
    push_cast
    ring

theorem Nm.Is.sm (hv : |v| ≤ 1) {a : Nm} (k : ℤ) (ha : a.Is n v S f) :
    (a.sm k).Is n v S fun s => k * f s := fun q => by
  obtain ⟨l, p, a1, a2, a3⟩ := ha q
  refine ⟨?_, fun j => (k : ℝ[X]) * p j, fun j => ?_, fun j i c => a2 j i fun d => c ?_,
    fun s s0 s1 => ?_⟩
  · show (a.rs.map (Row.sm k)).length ≤ jJ
    rwa [List.length_map]
  · show (rget (a.rs.map (Row.sm k)) j).Has X (C v) l1 (j + 1) _
    rw [rget_map]
    exact (a1 j).sm (size_poly hv) k
  · rw [← C_eq_intCast, coeff_C_mul, d, mul_zero]
  · have e : (dD : ℝ) * (k * f s) - ∑ j ∈ Finset.range jJ, s ^ j * ((k : ℝ[X]) * p j).eval (s ^ n) =
        k * ((dD : ℝ) * f s - ∑ j ∈ Finset.range jJ, s ^ j * (p j).eval (s ^ n)) := by
      simp only [eval_mul, eval_intCast]
      rw [mul_sub, Finset.mul_sum]
      exact congrArg₂ (fun x y : ℝ => x - y) (by ring) (Finset.sum_congr rfl fun j _ => by ring)
    rw [e, abs_mul]
    refine (mul_le_mul_of_nonneg_left (a3 s s0 s1) (abs_nonneg _)).trans (le_of_eq ?_)
    show _ = ((k.natAbs * a.ep : ℕ) : ℝ) * s ^ jJ
    push_cast [Nat.cast_natAbs]
    ring

theorem Row.Has.poly {r : Row} {a : ℝ} (h : r.Has 0 v (fun a => |a|) 1 a) :
    r.Has X (C v) l1 1 (C a) := by
  refine ⟨h.ok, ?_⟩
  have q := h.h
  have l := h.ok.l
  cases hF : r.F with
  | nil =>
    rw [hF] at q
    simpa [eL, l1_C] using q
  | cons w t =>
    rw [hF] at q l
    have : t = [] := List.eq_nil_of_length_eq_zero (by simpa using l)
    rw [this] at q ⊢
    simp only [eL, mul_zero, _root_.add_zero, ev4_C, ← C_sub, l1_C] at q ⊢
    exact q

theorem Nm.is_cst (hv : |v| ≤ 1) {c : Sc} {a : ℝ} (h : c.Is v a) (h0 : S 0 0) :
    (Nm.cst c).Is n v S fun _ => a := fun q => by
  have k := (h q).poly
  refine ⟨by simp [Nm.cst, jJ], fun j => if j = 0 then C ((dD : ℝ) * a) else 0, fun j => ?_,
    fun j i c => ?_, fun s s0 s1 => ?_⟩
  · cases j with
    | zero => simpa [Nm.cst, rget] using k
    | succ j => simpa [Nm.cst, rget] using Row.Has.zero (size_poly hv) (j + 1 + 1)
  · by_cases j0 : j = 0
    · rw [j0] at c ⊢
      cases i with
      | zero => exact h0
      | succ i => exact absurd (by simp) c
    · exact absurd (by simp [j0]) c
  · rw [Finset.sum_eq_single 0]
    · simp [Nm.cst]
    · intro j _ j0
      simp [j0]
    · intro h
      exact absurd (Finset.mem_range.2 (by unfold jJ; norm_num)) h

/-! ### Products -/

/-- **Rounding**, with the digits already found. -/
theorem Rep.mkN {A : Type*} [CommRing A] {x w : A} {N : A → ℝ} (s : Size x w N) {M b e T : ℕ} {P : ℤ} {q p : A}
    (h : Rep x w M b P q) (hb : b < hH) (hT : (T : ℤ) = P + (off M : ℕ)) (hp : N ((dD : A) * p - q) ≤ e) :
    (TM.mkN M T e).Has x w N M p := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  have k := Rep.mk (e := e) s ⟨l, h1, h2, h3, h4⟩ hb hp
  rw [h3] at hT k
  rwa [mkN_eq l h1 (h2.trans_lt hb) hT, ← mkR_eq l h1 (h2.trans_lt hb)]

theorem scale_poly (a : ℝ[X]) : ((dD : ℕ) : ℝ[X]) * (C ((dD : ℝ)⁻¹) * a) = a := by
  have e : ((dD : ℕ) : ℝ[X]) = C (dD : ℝ) := by simp
  rw [e, ← mul_assoc, ← C_mul, mul_inv_cancel₀ d_pos.ne', C_1, one_mul]

theorem nat_div_ge (a : ℕ) : (a : ℝ) / dD ≤ ((a / dD + 1 : ℕ) : ℝ) := by
  have h : a < a / dD * dD + dD := Nat.lt_div_mul_add (by unfold dD; norm_num)
  rw [div_le_iff₀ d_pos]
  have h2 : (a : ℝ) ≤ ((a / dD * dD + dD : ℕ) : ℝ) := by exact_mod_cast h.le
  refine h2.trans (le_of_eq ?_)
  push_cast
  ring

theorem Nm.Is.mul (hn : 0 < n) (hv : |v| ≤ 1) {a b : Nm} (ha : a.Is n v S f) (hb : b.Is n v S' g)
    (hS : ∀ j i k l, S j i → S' k l → S'' (j + k) (i + l)) :
    (a.mul b).Is n v S'' fun s => f s * g s := fun q => by
  have q' : (a.g = true ∧ b.g = true) ∧ (szR a.rs + 1) * (szR b.rs + 1) < hH := by
    simpa [Nm.mul, Nat.blt_eq] using q
  obtain ⟨l, p, a1, a2, a3⟩ := ha q'.1.1
  obtain ⟨l', p', b1, b2, b3⟩ := hb q'.1.2
  have s2 : szR a.rs * szR b.rs < hH := by nlinarith [q'.2]
  have JM : jJ ≤ jM := by unfold jJ jM; norm_num
  obtain ⟨L, hL⟩ : ∃ L, L = mulW jM 0 (mulQ (pkQ (off jM) jJ a.rs) (pkQ (off jM) jJ b.rs))
    (mulE (pkn a.rs) (pke a.rs) (pkn b.rs) (pke b.rs)) := ⟨_, rfl⟩
  have lL : L.length = jM := by rw [hL, len_mulW]
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ[X], c = fun r => C ((dD : ℝ)⁻¹) *
    ∑ i ∈ Finset.range (r + 1), p i * p' (r - i) := ⟨_, rfl⟩
  -- the rows of the product
  have R : ∀ r < jM, (rget L r).Has X (C v) l1 (r + 1) (c r) := by
    intro r hr
    obtain ⟨y, y1, y2⟩ := cvP_ok (size_poly hv) a.rs b.rs p p' r (fun i _ => a1 i) (fun i _ => b1 i) r le_rfl
    obtain ⟨n3, T, T1, T2⟩ := mulW_row a.rs b.rs l l' (fun i => (a1 i).ok) (fun i => (b1 i).ok) q'.2 (fun r _ => by
      obtain ⟨_, ⟨l, l1, l2, l3, _⟩, _⟩ := cvP_ok (size_poly hv) a.rs b.rs p p' r (fun i _ => a1 i) (fun i _ => b1 i) r le_rfl
      exact ⟨l, l1, l2, l3⟩) hr
    rw [hL, T2]
    refine Rep.mkN (size_poly hv) y1 n3 T1 ?_
    rw [hc]
    show l1 (((dD : ℕ) : ℝ[X]) * (C ((dD : ℝ)⁻¹) * _) - y) ≤ _
    rw [scale_poly]
    exact y2
  have T : (a.mul b).rs = L.take jJ := by
    rw [hL]
    rfl
  have E : (a.mul b).ep = (tlQ (pkn a.rs + pke a.rs) (pkn b.rs + pke b.rs) + szR a.rs * b.ep + a.ep * (szR b.rs + b.ep)) / dD + 1 +
      szR (L.drop jJ) := by
    rw [hL]
    rfl
  refine ⟨?_, fun r => if r < jJ then c r else 0, fun j => ?_, fun j i k => ?_, fun s s0 s1 => ?_⟩
  · rw [T, List.length_take]
    exact min_le_left _ _
  · rw [T]
    by_cases h : j < jJ
    · rw [rget_take _ _ _ h]
      simp only [h, ite_true]
      exact R j (h.trans_le JM)
    · rw [rget_ge _ j (by rw [List.length_take]; omega)]
      simp only [h, ite_false]
      exact Row.Has.zero (size_poly hv) _
  · by_cases h : j < jJ
    · simp only [h, ite_true, hc, coeff_C_mul, finsetSum_coeff] at k
      obtain ⟨t, ht, t1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul k)
      rw [coeff_mul] at t1
      obtain ⟨u, hu, u1⟩ := Finset.exists_ne_zero_of_sum_ne_zero t1
      have h1 := hS _ _ _ _ (a2 _ _ (left_ne_zero_of_mul u1)) (b2 _ _ (right_ne_zero_of_mul u1))
      rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hu, show t + (j - t) = j by
        have := Finset.mem_range.1 ht
        omega] at h1
      exact h1
    · simp [h] at k
  · -- the remainder
    have sJ : 0 ≤ s ^ jJ := pow_nonneg s0 _
    have ge : ∀ {m : ℕ}, jJ ≤ m → s ^ m ≤ s ^ jJ := fun h => pow_le_pow_of_le_one s0 s1 h
    obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, A = fun i => s ^ i * (p i).eval (s ^ n) := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, D = fun i => s ^ i * (p' i).eval (s ^ n) := ⟨_, rfl⟩
    have A0 : ∀ i, jJ ≤ i → A i = 0 := fun i hi => by
      rw [hA]
      show s ^ i * (p i).eval (s ^ n) = 0
      rw [Has.gone hv (a1 i) (l.trans hi), eval_zero, mul_zero]
    have D0 : ∀ i, jJ ≤ i → D i = 0 := fun i hi => by
      rw [hD]
      show s ^ i * (p' i).eval (s ^ n) = 0
      rw [Has.gone hv (b1 i) (l'.trans hi), eval_zero, mul_zero]
    have Ab : ∀ i, |A i| ≤ s ^ i * (rget a.rs i).sz := fun i => by
      rw [hA]
      show |s ^ i * (p i).eval (s ^ n)| ≤ _
      rw [abs_mul, abs_of_nonneg (pow_nonneg s0 i)]
      exact mul_le_mul_of_nonneg_left ((term_le hn s0 s1).trans (Has.sz hv (a1 i))) (pow_nonneg s0 i)
    have Db : ∀ i, |D i| ≤ s ^ i * (rget b.rs i).sz := fun i => by
      rw [hD]
      show |s ^ i * (p' i).eval (s ^ n)| ≤ _
      rw [abs_mul, abs_of_nonneg (pow_nonneg s0 i)]
      exact mul_le_mul_of_nonneg_left ((term_le hn s0 s1).trans (Has.sz hv (b1 i))) (pow_nonneg s0 i)
    have ext : ∀ F : ℕ → ℝ, (∀ i, jJ ≤ i → F i = 0) →
        ∑ i ∈ Finset.range jJ, F i = ∑ i ∈ Finset.range jM, F i := fun F h =>
      Finset.sum_subset (Finset.range_subset_range.2 JM) fun i _ hi =>
        h i (by simpa using hi)
    have sA : |∑ i ∈ Finset.range jM, A i| ≤ szR a.rs := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
        (szR_real a.rs jM))
      exact (Ab i).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ s0 s1))
    have sD : |∑ i ∈ Finset.range jM, D i| ≤ szR b.rs := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
        (szR_real b.rs jM))
      exact (Db i).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ s0 s1))
    obtain ⟨ra, hra⟩ : ∃ r : ℝ, r = (dD : ℝ) * f s - ∑ i ∈ Finset.range jM, A i := ⟨_, rfl⟩
    obtain ⟨rb, hrb⟩ : ∃ r : ℝ, r = (dD : ℝ) * g s - ∑ i ∈ Finset.range jM, D i := ⟨_, rfl⟩
    have ea : |ra| ≤ a.ep * s ^ jJ := by
      have := a3 s s0 s1
      rw [show ∑ j ∈ Finset.range jJ, s ^ j * (p j).eval (s ^ n) = ∑ i ∈ Finset.range jM, A i by
        rw [← ext A A0, hA]] at this
      rwa [hra]
    have eb : |rb| ≤ b.ep * s ^ jJ := by
      have := b3 s s0 s1
      rw [show ∑ j ∈ Finset.range jJ, s ^ j * (p' j).eval (s ^ n) = ∑ i ∈ Finset.range jM, D i by
        rw [← ext D D0, hD]] at this
      rwa [hrb]
    -- the product of the two sums
    have flip := Finset.sum_range_diag_flip jM fun i k => A i * D k
    have cr : ∀ r, (dD : ℝ) * (s ^ r * (c r).eval (s ^ n)) =
        ∑ k ∈ Finset.range (r + 1), A k * D (r - k) := by
      intro r
      rw [hc, hA, hD]
      simp only [eval_mul, eval_C, eval_finsetSum]
      rw [show (dD : ℝ) * (s ^ r * ((dD : ℝ)⁻¹ * ∑ i ∈ Finset.range (r + 1),
        (p i).eval (s ^ n) * (p' (r - i)).eval (s ^ n))) = ((dD : ℝ) * (dD : ℝ)⁻¹) * (s ^ r *
          ∑ i ∈ Finset.range (r + 1), (p i).eval (s ^ n) * (p' (r - i)).eval (s ^ n)) by ring,
        mul_inv_cancel₀ d_pos.ne', one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have : k ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [show s ^ r = s ^ k * s ^ (r - k) by rw [← pow_add]; congr 1; omega]
      ring
    have tail : |(∑ i ∈ Finset.range jM, A i) * (∑ i ∈ Finset.range jM, D i) -
        ∑ i ∈ Finset.range jM, ∑ k ∈ Finset.range (jM - i), A i * D k| ≤
        (tlQ (pkn a.rs + pke a.rs) (pkn b.rs + pke b.rs) : ℕ) * s ^ jJ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← tlQ_ok a.rs b.rs l l' s2]
      push_cast
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have i1 : i < jM := Finset.mem_range.1 hi
      have sp : ∑ k ∈ Finset.range jM, D k =
          ∑ k ∈ Finset.range (jM - i), D k + ∑ k ∈ Finset.range i, D (jM - i + k) := by
        rw [← Finset.sum_range_add, show jM - i + i = jM by omega]
      rw [sp, ← Finset.mul_sum, mul_add, add_sub_cancel_left, abs_mul]
      have t1 : |∑ k ∈ Finset.range i, D (jM - i + k)| ≤
          s ^ (jM - i) * ∑ k ∈ Finset.range i, ((rget b.rs (jM - i + k)).sz : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => (Db _).trans ?_
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one s0 s1 (Nat.le_add_right _ _)) (Nat.cast_nonneg _)
      refine (mul_le_mul (Ab i) t1 (abs_nonneg _) (mul_nonneg (pow_nonneg s0 _) (Nat.cast_nonneg _))).trans ?_
      rw [show s ^ i * ((rget a.rs i).sz : ℝ) * (s ^ (jM - i) * ∑ k ∈ Finset.range i, ((rget b.rs (jM - i + k)).sz : ℝ)) =
        ((rget a.rs i).sz : ℝ) * (∑ k ∈ Finset.range i, ((rget b.rs (jM - i + k)).sz : ℝ)) * (s ^ i * s ^ (jM - i)) by ring,
        ← pow_add, show i + (jM - i) = jM by omega, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (ge JM) (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
    have hi : |∑ r ∈ Finset.range jM, s ^ r * (c r).eval (s ^ n) -
        ∑ r ∈ Finset.range jJ, s ^ r * (c r).eval (s ^ n)| ≤ szR (L.drop jJ) * s ^ jJ := by
      have sp : jM = jJ + (jM - jJ) := by omega
      rw [sp, Finset.sum_range_add, add_sub_cancel_left]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun k => ((rget (L.drop jJ) k).sz : ℝ) * s ^ jJ) fun k hk => ?_).trans ?_
      · have k1 := Finset.mem_range.1 hk
        rw [abs_mul, abs_of_nonneg (pow_nonneg s0 _), rget_drop, mul_comm]
        exact mul_le_mul ((term_le hn s0 s1).trans (Has.sz hv (R _ (by omega)))) (ge (Nat.le_add_right _ _))
          (pow_nonneg s0 _) (Nat.cast_nonneg _)
      · rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (szR_real _ _) sJ
    have fin : ∑ j ∈ Finset.range jJ, s ^ j * (if j < jJ then c j else 0).eval (s ^ n) =
        ∑ r ∈ Finset.range jJ, s ^ r * (c r).eval (s ^ n) :=
      Finset.sum_congr rfl fun j hj => by
        have := Finset.mem_range.1 hj
        simp only [this, ite_true]
    show |(dD : ℝ) * (f s * g s) - ∑ j ∈ Finset.range jJ, s ^ j * (if j < jJ then c j else 0).eval (s ^ n)| ≤ _
    rw [fin, E]
    obtain ⟨sa, hsa⟩ : ∃ x, x = ∑ i ∈ Finset.range jM, A i := ⟨_, rfl⟩
    obtain ⟨sb, hsb⟩ : ∃ x, x = ∑ i ∈ Finset.range jM, D i := ⟨_, rfl⟩
    obtain ⟨m1, hm1⟩ : ∃ x, x = ∑ i ∈ Finset.range jM, ∑ k ∈ Finset.range (jM - i), A i * D k := ⟨_, rfl⟩
    obtain ⟨m2, hm2⟩ : ∃ x, x = ∑ r ∈ Finset.range jM, s ^ r * (c r).eval (s ^ n) := ⟨_, rfl⟩
    have m12 : (dD : ℝ) * m2 = m1 := by
      rw [hm2, hm1, ← flip, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => cr r
    rw [← hsa] at sA tail hra
    rw [← hsb] at sD tail hrb
    rw [← hm1] at tail
    rw [← hm2] at hi
    obtain ⟨m3, hm3⟩ : ∃ x, x = ∑ r ∈ Finset.range jJ, s ^ r * (c r).eval (s ^ n) := ⟨_, rfl⟩
    rw [← hm3] at hi ⊢
    have e1 : (dD : ℝ) * (f s * g s) - m3 = ((sa * sb - m1) + sa * rb + ra * (sb + rb)) / dD + (m2 - m3) := by
      have h1 : (dD : ℝ) * f s = sa + ra := by rw [hra]; ring
      have h2 : (dD : ℝ) * g s = sb + rb := by rw [hrb]; ring
      have h3 : (dD : ℝ) * (f s * g s) = (sa + ra) * (sb + rb) / dD := by
        rw [← h1, ← h2]
        have := d_pos.ne'
        field_simp
      rw [h3, ← m12]
      have := d_pos.ne'
      field_simp
      ring
    rw [e1]
    have b1' : |sb + rb| ≤ szR b.rs + b.ep := by
      refine (abs_add_le _ _).trans (add_le_add sD (eb.trans ?_))
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ s0 s1)
    have big : |sa * sb - m1 + sa * rb + ra * (sb + rb)| ≤
        ((tlQ (pkn a.rs + pke a.rs) (pkn b.rs + pke b.rs) + szR a.rs * b.ep + a.ep * (szR b.rs + b.ep) : ℕ) : ℝ) * s ^ jJ := by
      refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add tail
        (?_ : _ ≤ (szR a.rs : ℝ) * (b.ep * s ^ jJ)))) (?_ : _ ≤ a.ep * s ^ jJ * (szR b.rs + b.ep))).trans
          (le_of_eq ?_))
      · rw [abs_mul]
        exact mul_le_mul sA eb (abs_nonneg _) (Nat.cast_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul ea b1' (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) sJ)
      · push_cast
        ring
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos d_pos]
    have fl := nat_div_ge (tlQ (pkn a.rs + pke a.rs) (pkn b.rs + pke b.rs) + szR a.rs * b.ep + a.ep * (szR b.rs + b.ep))
    have h1 := div_le_div_of_nonneg_right big d_pos.le
    rw [mul_div_right_comm] at h1
    have h2 := mul_le_mul_of_nonneg_right fl sJ
    push_cast at h1 h2 hi ⊢
    linarith

end FHTZeros.TM
