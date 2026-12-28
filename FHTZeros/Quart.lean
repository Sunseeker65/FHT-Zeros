import FHTZeros.Value
import FHTZeros.FiveProgram

/-!
# cos 2πn / (j − 2 − 4n)

Near n = 1/4 and n = 3/4 the word with one factor t^n and the factor cos 2πn both have a zero.
-/

namespace FHTZeros.TM
open Set
set_option linter.unusedVariables false

theorem sinc_pos {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) : |Real.sin (Real.pi * x / 2) / x - Real.pi / 2| ≤ x ^ 2 := by
  have a := Real.pi_gt_three
  have b := Real.pi_lt_d2
  have y0 : 0 < Real.pi * x / 2 := by positivity
  have c := Real.sin_lt y0
  have d := Real.sin_gt_sub_cube y0
  have e : Real.pi ^ 3 ≤ 32 := (pow_le_pow_left₀ (by linarith) b.le 3).trans (by norm_num)
  rw [show Real.sin (Real.pi * x / 2) / x - Real.pi / 2 = (Real.sin (Real.pi * x / 2) - Real.pi * x / 2) / x by
    field_simp, abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_le]
  have f : (Real.pi * x / 2) ^ 3 / 6 ≤ x ^ 2 * x := by
    have := mul_le_mul_of_nonneg_right e (pow_pos h0 3).le
    linarith [pow_pos h0 3]
  constructor <;> nlinarith [pow_pos h0 3]

theorem sinc_ne {x : ℝ} (h0 : x ≠ 0) (h1 : |x| ≤ 1 / 2) : |Real.sin (Real.pi * x / 2) / x - Real.pi / 2| ≤ x ^ 2 := by
  rcases lt_or_gt_of_ne h0 with h | h
  · have := sinc_pos (x := -x) (by linarith) (by rwa [abs_of_neg h] at h1)
    rwa [show Real.pi * -x / 2 = -(Real.pi * x / 2) by ring, Real.sin_neg, neg_div_neg_eq, neg_sq] at this
  · exact sinc_pos h (by rwa [abs_of_pos h] at h1)

theorem quart_is {p : Pl} {n v : ℝ} (hv : |v| ≤ 1) (hp : p.At n v) (j : ℕ) (x0 : (j : ℝ) - 2 - 4 * n ≠ 0) :
    (p.quart j).Is v (Real.cos (2 * (Real.pi * n)) / ((j : ℝ) - 2 - 4 * n)) := fun g => by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (j : ℝ) - 2 - 4 * n := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = (4 * p.N0 - ((j : ℤ) - 2) * p.R).natAbs + 4 * p.W.natAbs := ⟨_, rfl⟩
  have g' : ((0 < p.R ∧ 2 * d ≤ p.R) ∧ (j = 3 ∨ j = 5)) := by
    have : (Nat.blt 0 p.R && Nat.ble (2 * d) p.R && (Nat.beq j 3 || Nat.beq j 5)) = true := by
      rw [hd]
      exact g
    simpa [Nat.blt_eq, Nat.ble_eq] using this
  obtain ⟨⟨hR, dR⟩, hj⟩ := g'
  have R0 : (0 : ℝ) < p.R := by exact_mod_cast hR
  have ex : (p.R : ℝ) * |x| ≤ d := by
    have e : (p.R : ℝ) * x = -(((4 * p.N0 - ((j : ℤ) - 2) * p.R : ℤ) : ℝ) + 4 * p.W * v) := by
      have : (p.R : ℝ) * n = p.N0 + p.W * v := hp
      rw [hx]
      push_cast
      linear_combination (-4) * this
    rw [show (p.R : ℝ) * |x| = |(p.R : ℝ) * x| by rw [abs_mul, abs_of_pos R0], e, abs_neg, hd, Nat.cast_add, Nat.cast_mul, Nat.cast_natAbs,
      Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_of_le_one_right (by positivity) hv
  have x1 : |x| ≤ 1 / 2 := by
    have : (2 : ℝ) * d ≤ p.R := by exact_mod_cast dR
    by_contra c
    push Not at c
    nlinarith
  have main : |Real.cos (2 * (Real.pi * n)) / x - ((4 - (j : ℤ) : ℤ) : ℝ) * (Real.pi / 2)| ≤ x ^ 2 := by
    have s := sinc_ne (hx ▸ x0) x1
    rcases hj with hj | hj
    · have : Real.cos (2 * (Real.pi * n)) = Real.sin (Real.pi * x / 2) := by
        rw [← Real.cos_pi_div_two_sub, hx, hj]
        congr 1
        push_cast
        ring
      rw [this, hj]
      norm_num
      exact s
    · have : Real.cos (2 * (Real.pi * n)) = -Real.sin (Real.pi * x / 2) := by
        rw [← Real.cos_add_pi_div_two, ← Real.cos_two_pi_sub, hx, hj]
        congr 1
        push_cast
        ring
      rw [this, hj, neg_div]
      norm_num
      rw [← abs_neg]
      convert s using 2
      ring
  have d0 := d_pos
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = piN * dD / 200000000000000000000 := ⟨_, rfl⟩
  have pc : |(dD : ℝ) * (Real.pi / 2) - m| ≤ 2 := by
    have a := fl1 (piN * dD) (k := 200000000000000000000) (by norm_num)
    have b := pi_near
    rw [← hm] at a
    have e : (dD : ℝ) * (Real.pi / 2) - m = (dD : ℝ) / 2 * (Real.pi - (piN : ℝ) / 100000000000000000000) +
        (((piN * dD : ℤ) : ℝ) / ((200000000000000000000 : ℤ) : ℝ) - (m : ℝ)) := by
      push_cast
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (dD : ℝ) / 2)]
    have : (dD : ℝ) / 2 * (1 / 100000000000000000000) ≤ 1 := by
      unfold dD
      norm_num
    have := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ (dD : ℝ) / 2)
    linarith
  have fl : (dD : ℝ) * x ^ 2 ≤ ((dD * d * d / (p.R * p.R) + 1 : ℕ) : ℝ) := by
    have RR : 0 < p.R * p.R := Nat.mul_pos hR hR
    have a : dD * d * d < dD * d * d / (p.R * p.R) * (p.R * p.R) + p.R * p.R := Nat.lt_div_mul_add RR
    have b : ((dD * d * d : ℕ) : ℝ) ≤ ((dD * d * d / (p.R * p.R) + 1 : ℕ) : ℝ) * ((p.R * p.R : ℕ) : ℝ) := by
      have : dD * d * d ≤ (dD * d * d / (p.R * p.R) + 1) * (p.R * p.R) := by
        rw [add_mul, one_mul]
        exact a.le
      exact_mod_cast this
    have c : ((p.R : ℝ) * |x|) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) ex 2
    rw [mul_pow, sq_abs] at c
    have RR' : (0 : ℝ) < ((p.R * p.R : ℕ) : ℝ) := by exact_mod_cast RR
    refine le_of_mul_le_mul_right (le_trans ?_ b) RR'
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left c d0.le]
  refine has_one ?_
  rw [← hx]
  have e : ev4 v ⟨(4 - (j : ℤ)) * (piN * dD / 200000000000000000000), 0, 0, 0⟩ = ((4 - (j : ℤ) : ℤ) : ℝ) * m := by
    rw [hm]
    simp [ev4]
  have s1 : |((4 - (j : ℤ) : ℤ) : ℝ)| = 1 := by
    rcases hj with hj | hj <;> rw [hj] <;> norm_num
  rw [← hd, show (dD * d * d / (p.R * p.R) + 3 : ℕ) = dD * d * d / (p.R * p.R) + 1 + 2 by ring, Nat.cast_add _ 2]
  show |(dD : ℝ) * (Real.cos (2 * (Real.pi * n)) / x) - ev4 v ⟨(4 - (j : ℤ)) * (piN * dD / 200000000000000000000), 0, 0, 0⟩| ≤ _
  rw [e, show (dD : ℝ) * (Real.cos (2 * (Real.pi * n)) / x) - ((4 - (j : ℤ) : ℤ) : ℝ) * m =
    dD * (Real.cos (2 * (Real.pi * n)) / x - ((4 - (j : ℤ) : ℤ) : ℝ) * (Real.pi / 2)) +
    ((4 - (j : ℤ) : ℤ) : ℝ) * (dD * (Real.pi / 2) - m) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos d0]
    exact (mul_le_mul_of_nonneg_left main d0.le).trans fl
  · rw [abs_mul, s1, one_mul]
    exact_mod_cast pc

end FHTZeros.TM
