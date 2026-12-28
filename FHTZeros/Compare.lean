import FHTZeros.Definitions

/-!
# Comparison for the three linear equations far out

An error E that solves E' = cE + ρ, E' = −cE + ρ or E' = ρ with a small remainder ρ is small. c = 3/2.
-/

namespace FHTZeros.TM
open Set Filter Topology
set_option linter.unusedVariables false

/-- A function on [1, ∞) with derivative ≤ 0 and limit 0 is ≥ 0. -/
theorem nonneg_of_tail {h h' : ℝ → ℝ} (hd : ∀ s, 1 ≤ s → HasDerivAt h (h' s) s) (hn : ∀ s, 1 ≤ s → h' s ≤ 0)
    (hl : Tendsto h atTop (𝓝 0)) : ∀ s, 1 ≤ s → 0 ≤ h s := by
  have a : AntitoneOn h (Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Ici] at hs
      exact (hd s hs.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hs
      rw [(hd s hs.le).deriv]
      exact hn s hs.le
  intro s hs
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop s] with x hx
  exact a hs (hs.trans hx) hx

/-- A function on [1, ∞) with derivative ≥ 0 and start value ≥ 0 is ≥ 0. -/
theorem nonneg_of_start {h h' : ℝ → ℝ} (hd : ∀ s, 1 ≤ s → HasDerivAt h (h' s) s) (hn : ∀ s, 1 ≤ s → 0 ≤ h' s)
    (h1 : 0 ≤ h 1) : ∀ s, 1 ≤ s → 0 ≤ h s := by
  have a : MonotoneOn h (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Ici] at hs
      exact (hd s hs.le).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hs
      rw [(hd s hs.le).deriv]
      exact hn s hs.le
  intro s hs
  exact h1.trans (a (mem_Ici.2 le_rfl) hs hs)

/-- ∫_s^∞ e^(−c(x−s)) (x/s)^m dx ≤ T m for s ≥ 1. -/
noncomputable def tC : ℕ → ℝ
  | 0 => 2 / 3
  | m + 1 => 2 / 3 * (1 + (m + 1) * tC m)

theorem tC_pos : ∀ m : ℕ, 0 < tC m
  | 0 => by norm_num [tC]
  | m + 1 => by
      have := tC_pos m
      rw [tC]
      positivity

theorem super (m : ℕ) : ∀ k : ℝ, k ≤ m → ∃ W W' : ℝ → ℝ, ∀ s : ℝ, 1 ≤ s →
    HasDerivAt W (W' s) s ∧ 0 ≤ W s ∧ W s ≤ tC m * s ^ k ∧ s ^ k ≤ 3 / 2 * W s - W' s := by
  induction m with
  | zero =>
    intro k hk
    refine ⟨fun s => 2 / 3 * s ^ k, fun s => 2 / 3 * (k * s ^ (k - 1)), fun s hs => ?_⟩
    have s0 : 0 < s := one_pos.trans_le hs
    have p := Real.rpow_pos_of_pos s0 k
    have q := Real.rpow_pos_of_pos s0 (k - 1)
    refine ⟨(Real.hasDerivAt_rpow_const (Or.inl s0.ne')).const_mul _, by positivity, le_rfl, ?_⟩
    have : k * s ^ (k - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simpa using hk) q.le
    linarith
  | succ m ih =>
    intro k hk
    obtain ⟨W, W', h⟩ := ih (k - 1) (by push_cast at hk; linarith)
    refine ⟨fun s => 2 / 3 * (s ^ k + (m + 1) * W s),
      fun s => 2 / 3 * (k * s ^ (k - 1) + (m + 1) * W' s), fun s hs => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := h s hs
    have s0 : 0 < s := one_pos.trans_le hs
    have p := Real.rpow_pos_of_pos s0 k
    have q := Real.rpow_pos_of_pos s0 (k - 1)
    have m0 : (0 : ℝ) < m + 1 := by positivity
    refine ⟨((Real.hasDerivAt_rpow_const (Or.inl s0.ne')).add (h1.const_mul _)).const_mul _,
      by positivity, ?_, ?_⟩
    · have le : s ^ (k - 1) ≤ s ^ k := Real.rpow_le_rpow_of_exponent_le hs (by linarith)
      have := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left le (tC_pos m).le)) m0.le
      rw [tC]
      linarith
    · have a := mul_le_mul_of_nonneg_left h4 m0.le
      have b : k * s ^ (k - 1) ≤ (m + 1) * s ^ (k - 1) :=
        mul_le_mul_of_nonneg_right (by push_cast at hk; exact hk) q.le
      have : 2 / 3 * (k * s ^ (k - 1) + (m + 1) * W' s) ≤ (m + 1) * W s := by linarith
      linarith

variable {E ρ : ℝ → ℝ} {k e d : ℝ}

theorem ex_deriv (c s : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (c * s)) (c * Real.exp (c * s)) s := by
  have := ((hasDerivAt_id' s).const_mul c).exp
  simpa [mul_comm] using this

/-- E' = cE + ρ with e^(−cs) E → 0. -/
theorem lead_le {m : ℕ} (hk : k ≤ m) (he : 0 ≤ e) (hE : ∀ s, 1 ≤ s → HasDerivAt E (3 / 2 * E s + ρ s) s)
    (hρ : ∀ s, 1 ≤ s → |ρ s| ≤ e * s ^ k) (hl : Tendsto (fun s => Real.exp (-(3 / 2) * s) * E s) atTop (𝓝 0)) :
    ∀ s, 1 ≤ s → |E s| ≤ e * tC m * s ^ k := by
  obtain ⟨W, W', h⟩ := super m k hk
  -- e^(−cs) s^k → 0
  have lim : Tendsto (fun s => Real.exp (-(3 / 2) * s) * W s) atTop (𝓝 0) := by
    have a : Tendsto (fun s : ℝ => tC m * (s ^ k * Real.exp (-(3 / 2) * s))) atTop (𝓝 (tC m * 0)) :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k (3 / 2) (by norm_num)).const_mul _
    rw [mul_zero] at a
    refine squeeze_zero' ?_ ?_ a
    · filter_upwards [eventually_ge_atTop 1] with s hs
      exact mul_nonneg (Real.exp_pos _).le (h s hs).2.1
    · filter_upwards [eventually_ge_atTop 1] with s hs
      have := mul_le_mul_of_nonneg_left (h s hs).2.2.1 (Real.exp_pos (-(3 / 2) * s)).le
      linarith
  have key : ∀ σ : ℝ, |σ| = 1 → ∀ s, 1 ≤ s → 0 ≤ e * W s + σ * E s := by
    intro σ hσ s hs
    have := nonneg_of_tail (h := fun s => Real.exp (-(3 / 2) * s) * (e * W s + σ * E s))
      (h' := fun s => Real.exp (-(3 / 2) * s) * (e * (W' s - 3 / 2 * W s) + σ * ρ s))
      (fun s hs => by
        have a := (ex_deriv (-(3 / 2)) s).mul (((h s hs).1.const_mul e).add ((hE s hs).const_mul σ))
        refine a.congr_deriv ?_
        simp only [Pi.add_apply]
        ring)
      (fun s hs => by
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
        have a := mul_le_mul_of_nonneg_left (h s hs).2.2.2 he
        have b : |σ * ρ s| ≤ e * s ^ k := by
          rw [abs_mul, hσ, one_mul]
          exact hρ s hs
        have c := (abs_le.1 b).2
        linarith)
      (by
        have a := (lim.const_mul e).add (hl.const_mul σ)
        simp only [mul_zero, add_zero] at a
        refine a.congr fun s => ?_
        ring) s hs
    exact nonneg_of_mul_nonneg_right this (Real.exp_pos _)
  intro s hs
  have a := key 1 (by simp) s hs
  have b := key (-1) (by simp) s hs
  have c := mul_le_mul_of_nonneg_left (h s hs).2.2.1 he
  rw [abs_le]
  constructor <;> linarith

/-- E' = −cE + ρ. -/
theorem lag_le (hk : 0 ≤ k) (he : 0 ≤ e) (hd : |E 1| ≤ d) (hE : ∀ s, 1 ≤ s → HasDerivAt E (-(3 / 2) * E s + ρ s) s)
    (hρ : ∀ s, 1 ≤ s → |ρ s| ≤ e * s ^ k) : ∀ s, 1 ≤ s → |E s| ≤ (e + d) * s ^ k := by
  have d0 : 0 ≤ d := (abs_nonneg _).trans hd
  have key : ∀ σ : ℝ, |σ| = 1 → ∀ s, 1 ≤ s → 0 ≤ (e + d) * s ^ k + σ * E s := by
    intro σ hσ s hs
    have := nonneg_of_start (h := fun s => Real.exp (3 / 2 * s) * ((e + d) * s ^ k + σ * E s))
      (h' := fun s => Real.exp (3 / 2 * s) * (3 / 2 * ((e + d) * s ^ k) + (e + d) * (k * s ^ (k - 1)) + σ * ρ s))
      (fun s hs => by
        have s0 : 0 < s := one_pos.trans_le hs
        have a := (ex_deriv (3 / 2) s).mul (((Real.hasDerivAt_rpow_const (p := k) (Or.inl s0.ne')).const_mul (e + d)).add
          ((hE s hs).const_mul σ))
        refine a.congr_deriv ?_
        simp only [Pi.add_apply]
        ring)
      (fun s hs => by
        have s0 : 0 < s := one_pos.trans_le hs
        refine mul_nonneg (Real.exp_pos _).le ?_
        have b : |σ * ρ s| ≤ e * s ^ k := by
          rw [abs_mul, hσ, one_mul]
          exact hρ s hs
        have c := (abs_le.1 b).1
        have p := Real.rpow_pos_of_pos s0 k
        have q := Real.rpow_pos_of_pos s0 (k - 1)
        have r : 0 ≤ (e + d) * (k * s ^ (k - 1)) := by positivity
        have t : 0 ≤ d * s ^ k := by positivity
        have t' : 0 ≤ e * s ^ k := by positivity
        linarith)
      (by
        refine mul_nonneg (Real.exp_pos _).le ?_
        have b : |σ * E 1| ≤ d := by
          rw [abs_mul, hσ, one_mul]
          exact hd
        have c := (abs_le.1 b).1
        rw [Real.one_rpow]
        linarith) s hs
    exact nonneg_of_mul_nonneg_right this (Real.exp_pos _)
  intro s hs
  have a := key 1 (by simp) s hs
  have b := key (-1) (by simp) s hs
  rw [abs_le]
  constructor <;> linarith

/-- E' = ρ. -/
theorem prim_le (hk : 1 ≤ k) (he : 0 ≤ e) (hd : |E 1| ≤ d) (hE : ∀ s, 1 ≤ s → HasDerivAt E (ρ s) s)
    (hρ : ∀ s, 1 ≤ s → |ρ s| ≤ e * s ^ (k - 1)) : ∀ s, 1 ≤ s → |E s| ≤ (e + d) * s ^ k := by
  have d0 : 0 ≤ d := (abs_nonneg _).trans hd
  have key : ∀ σ : ℝ, |σ| = 1 → ∀ s, 1 ≤ s → 0 ≤ (e + d) * s ^ k + σ * E s := by
    intro σ hσ s hs
    exact nonneg_of_start (h := fun s => (e + d) * s ^ k + σ * E s)
      (h' := fun s => (e + d) * (k * s ^ (k - 1)) + σ * ρ s)
      (fun s hs => by
        have s0 : 0 < s := one_pos.trans_le hs
        exact ((Real.hasDerivAt_rpow_const (p := k) (Or.inl s0.ne')).const_mul (e + d)).add
          ((hE s hs).const_mul σ))
      (fun s hs => by
        have s0 : 0 < s := one_pos.trans_le hs
        have b : |σ * ρ s| ≤ e * s ^ (k - 1) := by
          rw [abs_mul, hσ, one_mul]
          exact hρ s hs
        have c := (abs_le.1 b).1
        have q := Real.rpow_pos_of_pos s0 (k - 1)
        have r : (e + d) * s ^ (k - 1) ≤ (e + d) * (k * s ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left q.le hk) (by positivity)
        have t : 0 ≤ d * s ^ (k - 1) := by positivity
        linarith)
      (by
        have b : |σ * E 1| ≤ d := by
          rw [abs_mul, hσ, one_mul]
          exact hd
        have c := (abs_le.1 b).1
        rw [Real.one_rpow]
        linarith) s hs
  intro s hs
  have a := key 1 (by simp) s hs
  have b := key (-1) (by simp) s hs
  rw [abs_le]
  constructor <;> linarith

end FHTZeros.TM
