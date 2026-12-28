import FHTZeros.Scalar
import FHTZeros.DFiveNumber

/-!
# Polynomials with the sum of the coefficients as size
-/

namespace FHTZeros.TM
open Polynomial
set_option linter.unusedVariables false

/-- The sum of the absolute values of the coefficients. -/
noncomputable def l1 (p : ℝ[X]) : ℝ := p.sum fun _ a => |a|

theorem l1_eq {p : ℝ[X]} {M : ℕ} (h : p.natDegree < M) :
    l1 p = ∑ i ∈ Finset.range M, |p.coeff i| :=
  Polynomial.sum_over_range' p (fun _ => abs_zero) M h

theorem l1_nonneg (p : ℝ[X]) : 0 ≤ l1 p := by
  rw [l1_eq (Nat.lt_succ_self _)]
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l1_add (p q : ℝ[X]) : l1 (p + q) ≤ l1 p + l1 q := by
  have hp : p.natDegree < max p.natDegree q.natDegree + 1 := by omega
  have hq : q.natDegree < max p.natDegree q.natDegree + 1 := by omega
  have hs : (p + q).natDegree < max p.natDegree q.natDegree + 1 :=
    Nat.lt_succ_of_le (natDegree_add_le _ _)
  rw [l1_eq hp, l1_eq hq, l1_eq hs, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [coeff_add]
  exact abs_add_le _ _

theorem l1_zero : l1 0 = 0 := by simp [l1]

theorem l1_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) : l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1_add _ _).trans (by linarith)

theorem l1_monomial (i : ℕ) (a : ℝ) : l1 (monomial i a) = |a| := by
  unfold l1
  exact sum_monomial_index a _ abs_zero

theorem l1_monomial_mul (i : ℕ) (a : ℝ) (q : ℝ[X]) : l1 (monomial i a * q) ≤ |a| * l1 q := by
  have e : monomial i a * q = ∑ k ∈ Finset.range (q.natDegree + 1), monomial (i + k) (a * q.coeff k) := by
    conv_lhs => rw [q.as_sum_range]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => monomial_mul_monomial _ _ _ _
  rw [e, l1_eq (Nat.lt_succ_self q.natDegree), Finset.mul_sum]
  refine (l1_sum _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [l1_monomial, abs_mul]

theorem l1_mul (p q : ℝ[X]) : l1 (p * q) ≤ l1 p * l1 q := by
  have e : p * q = ∑ i ∈ Finset.range (p.natDegree + 1), monomial i (p.coeff i) * q := by
    conv_lhs => rw [p.as_sum_range]
    rw [Finset.sum_mul]
  rw [e, l1_eq (Nat.lt_succ_self p.natDegree), Finset.sum_mul]
  exact (l1_sum _ _).trans (Finset.sum_le_sum fun i _ => l1_monomial_mul _ _ _)

theorem l1_C (a : ℝ) : l1 (C a) = |a| := by
  rw [← monomial_zero_left]
  exact l1_monomial 0 a

theorem size_poly {v : ℝ} (hv : |v| ≤ 1) : Size (X : ℝ[X]) (C v) l1 :=
  ⟨l1_add, l1_mul, l1_nonneg, fun k => by
    rw [← C_eq_intCast]
    exact (l1_C _).le, by
    rw [← monomial_one_one_eq_X, l1_monomial, abs_one], by rwa [l1_C], fun a => by
    have e : ((dD : ℕ) : ℝ[X]) = C (dD : ℝ) := by simp
    have h1 : l1 a = l1 (C ((dD : ℝ)⁻¹) * (C (dD : ℝ) * a)) := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ d_pos.ne', C_1, one_mul]
    have h2 := l1_mul (C ((dD : ℝ)⁻¹)) (C (dD : ℝ) * a)
    rw [← h1, l1_C, abs_of_pos (inv_pos.2 d_pos)] at h2
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left h2 d_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ d_pos.ne', one_mul] at h3⟩

theorem coeff_le (p : ℝ[X]) {M : ℕ} (h : p.natDegree < M) (w : ℕ → ℝ) {B : ℝ}
    (hw : ∀ i, p.coeff i ≠ 0 → |w i| ≤ B) (B0 : 0 ≤ B) :
    |∑ i ∈ Finset.range M, p.coeff i * w i| ≤ l1 p * B := by
  rw [l1_eq h, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  by_cases c : p.coeff i = 0
  · rw [c]
    simp
  · exact mul_le_mul_of_nonneg_left (hw i c) (abs_nonneg _)

theorem eval_le (p : ℝ[X]) {x : ℝ} (hx : |x| ≤ 1) : |p.eval x| ≤ l1 p := by
  rw [eval_eq_sum_range]
  refine (coeff_le p (Nat.lt_succ_self _) (fun i => x ^ i) (B := 1) (fun i _ => ?_) zero_le_one).trans ?_
  · rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hx
  · rw [mul_one]

theorem ev4_C (v : ℝ) (w : V4) : ev4 (C v) w = C (ev4 v w) := by
  unfold ev4
  simp

/-- The coefficients of a row. -/
theorem coeff_eL (v : ℝ) : ∀ (l : List V4) (i : ℕ),
    (eL (X : ℝ[X]) (C v) l).coeff i = ev4 v (l.getD i V4.z)
  | [], i => by simp [eL, ev4, V4.z]
  | w :: l, 0 => by simp [eL, ev4_C]
  | w :: l, i + 1 => by
      rw [eL, coeff_add, ev4_C, coeff_C_succ, zero_add, coeff_X_mul, coeff_eL v l i]
      simp

theorem eval_eL (v x : ℝ) : ∀ l : List V4, (eL (X : ℝ[X]) (C v) l).eval x = eL x v l
  | [] => by simp [eL]
  | w :: l => by simp [eL, ev4_C, eval_eL v x l]

end FHTZeros.TM
