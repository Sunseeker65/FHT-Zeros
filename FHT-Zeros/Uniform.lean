import FHTZeros.LogConvex

/-!
# The numbers K₀, I₁ and D of the chain, for all n at once

K₀, I₁ = `intB` and D = `dFive` are the numbers in the closed form of u₅. All three are
logarithmically convex in n. As a first use `K_between` bounds K₀ for every real n between 1/3 and
2/3 from its values at the three points 1/3, 1/2 and 2/3.
-/

namespace FHTZeros
open Set MeasureTheory FHTNum
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

theorem geo_K : Geo Kg := by
  have h : Geo fun n => ∫ y in Ioi (0 : ℝ), Real.exp (-(2 * y)) * y ^ n :=
    Geo.integral (f := fun n y => Real.exp (-(2 * y)) * y ^ n) measurableSet_Ioi
      (fun y hy => (geo_const (Real.exp_pos (-(2 * y))).le).mul (geo_rpow (mem_Ioi.mp hy).le))
      (fun n n0 _ => gi_int two_pos n0.le)
  exact h

theorem geo_A {τ : ℝ} (hτ : 0 ≤ τ) : Geo fun n => Ag n τ := by
  have h : Geo fun n => ∫ x in Ioi (0 : ℝ), Real.exp (-(2 * x)) * (τ + x) ^ n :=
    Geo.integral (f := fun n x => Real.exp (-(2 * x)) * (τ + x) ^ n) measurableSet_Ioi
      (fun x hx => (geo_const (Real.exp_pos (-(2 * x))).le).mul
        (geo_rpow (add_nonneg hτ (mem_Ioi.mp hx).le)))
      (fun n n0 n1 => far_int n0 n1 hτ)
  exact h

/-- Integrals from 0 to τ. -/
theorem Geo.upto {τ : ℝ} (hτ : 0 ≤ τ) {f : ℝ → ℝ → ℝ} (hf : ∀ y, 0 ≤ y → Geo fun n => f n y)
    (hc : ∀ n, 0 < n → n < 1 → Continuous (f n)) : Geo fun n => ∫ y in (0 : ℝ)..τ, f n y := by
  have h : Geo fun n => ∫ y in Ioc (0 : ℝ) τ, f n y :=
    Geo.integral (f := f) measurableSet_Ioc (fun y hy => hf y hy.1.le)
      (fun n n0 n1 => (hc n n0 n1).integrableOn_Ioc)
  exact h.congr fun n _ _ => intervalIntegral.integral_of_le hτ

theorem geo_B {τ : ℝ} (hτ : 0 ≤ τ) : Geo fun n => Bg n τ := by
  have h : Geo fun n => ∫ y in (0 : ℝ)..τ, Real.exp (2 * y) * y ^ n :=
    Geo.upto (f := fun n y => Real.exp (2 * y) * y ^ n) hτ
      (fun y hy => (geo_const (Real.exp_pos (2 * y)).le).mul (geo_rpow hy))
      (fun n n0 _ => powI_cont n0)
  have k := (geo_const (Real.exp_pos (-(2 * τ))).le).mul h
  exact k

theorem geo_I : Geo intB := by
  have h : Geo fun n => ∫ τ in Ioi (0 : ℝ), Real.exp (-(2 * τ)) * τ ^ n * Ag n τ * Bg n τ :=
    Geo.integral (f := fun n τ => Real.exp (-(2 * τ)) * τ ^ n * Ag n τ * Bg n τ) measurableSet_Ioi
      (fun τ hτ => (((geo_const (Real.exp_pos (-(2 * τ))).le).mul
        (geo_rpow (mem_Ioi.mp hτ).le)).mul (geo_A (mem_Ioi.mp hτ).le)).mul
          (geo_B (mem_Ioi.mp hτ).le))
      (fun n n0 n1 => pB_int n0 n1)
  exact h

theorem geo_av {t : ℝ} (ht : 0 ≤ t) : Geo fun n => av n t :=
  (geo_A ht).congr fun n n0 n1 => av_eq n0 n1 ht

theorem geo_qq {t : ℝ} (ht : 0 ≤ t) : Geo fun n => qq n t := by
  have h : Geo fun n => ∫ y in (0 : ℝ)..t, y ^ n * Bg n y :=
    Geo.upto (f := fun n y => y ^ n * Bg n y) ht (fun y hy => (geo_rpow hy).mul (geo_B hy))
      (fun n n0 n1 => ((p_po n0 n1).mul (b_po n0 n1)).1)
  exact h

theorem geo_D : Geo dFive := by
  have h : Geo fun n => ∫ t in Ioi (0 : ℝ), ex t *
      (8 * (t ^ n * av n t * Bg n t * qq n t) +
        2 * (t ^ n * (av n t * av n t) * (Bg n t * Bg n t))) := by
    refine Geo.integral (f := fun n t => ex t * (8 * (t ^ n * av n t * Bg n t * qq n t) +
      2 * (t ^ n * (av n t * av n t) * (Bg n t * Bg n t)))) measurableSet_Ioi (fun t ht => ?_)
      (fun n n0 n1 => ?_)
    · have t0 : 0 ≤ t := (mem_Ioi.mp ht).le
      have p := geo_rpow t0
      have a := geo_av t0
      have b := geo_B t0
      have q := geo_qq t0
      exact (geo_const (ex_pos t).le).mul
        (((geo_const (by norm_num : (0 : ℝ) ≤ 8)).mul (((p.mul a).mul b).mul q)).add
          ((geo_const (by norm_num : (0 : ℝ) ≤ 2)).mul ((p.mul (a.mul a)).mul (b.mul b))))
    · have p := p_po n0 n1
      have a := av_po n0 n1
      have b := b_po n0 n1
      have q := qq_po n0 n1
      exact Po.integrable (((((p.mul a).mul b).mul q).smul 8).add
        (((p.mul (a.mul a)).mul (b.mul b)).smul 2))
  refine h.congr fun n n0 n1 => ?_
  rw [d_int n0 n1]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  show ex t * (8 * (t ^ n * av n t * Bg n t * qq n t) + 2 * (t ^ n * av n t ^ 2 * Bg n t ^ 2)) =
    ex t * (8 * (t ^ n * av n t * Bg n t * qq n t) +
      2 * (t ^ n * (av n t * av n t) * (Bg n t * Bg n t)))
  ring

/-- K₀ for every real n from 1/3 to 1/2, from three values. The two bounds differ by at most 4 %. -/
theorem K_between_left {n : ℝ} (h0 : 1 / 3 ≤ n) (h1 : n ≤ 1 / 2) :
    (4 - 6 * n) * (313328 / 1000000) - (3 - 6 * n) * (284348 / 1000000) ≤ Kg n ∧
      Kg n ≤ (3 - 6 * n) * (354380 / 1000000) + (6 * n - 2) * (313329 / 1000000) := by
  have v1 := value_two_third
  have v2 := value_two_half
  have v3 := value_two_twothirds
  rw [← Kg_eq] at v1 v2 v3
  have u := geo_K.chord (a := 1 / 3) (b := 1 / 2) (n := n) (by norm_num) (by norm_num)
    (by norm_num) h0 h1
  have l := geo_K.below_left (n := n) (b := 1 / 2) (c := 2 / 3) (by linarith) (by norm_num) h1
    (by norm_num)
  have m1 := mul_le_mul_of_nonneg_left v1.2 (by linarith : 0 ≤ 1 / 2 - n)
  have m2 := mul_le_mul_of_nonneg_left v2.2 (by linarith : 0 ≤ n - 1 / 3)
  have m3 := mul_le_mul_of_nonneg_left v2.1 (by linarith : 0 ≤ 2 / 3 - n)
  have m4 := mul_le_mul_of_nonneg_left v3.2 (by linarith : 0 ≤ 1 / 2 - n)
  constructor
  · linarith
  · linarith

/-- K₀ for every real n from 1/2 to 2/3, from three values. -/
theorem K_between_right {n : ℝ} (h0 : 1 / 2 ≤ n) (h1 : n ≤ 2 / 3) :
    (6 * n - 2) * (313328 / 1000000) - (6 * n - 3) * (354380 / 1000000) ≤ Kg n ∧
      Kg n ≤ (4 - 6 * n) * (313329 / 1000000) + (6 * n - 3) * (284348 / 1000000) := by
  have v1 := value_two_third
  have v2 := value_two_half
  have v3 := value_two_twothirds
  rw [← Kg_eq] at v1 v2 v3
  have u := geo_K.chord (a := 1 / 2) (b := 2 / 3) (n := n) (by norm_num) (by norm_num)
    (by norm_num) h0 h1
  have l := geo_K.below_right (a := 1 / 3) (b := 1 / 2) (n := n) (by norm_num) (by linarith)
    (by norm_num) h0
  have m1 := mul_le_mul_of_nonneg_left v2.2 (by linarith : 0 ≤ 2 / 3 - n)
  have m2 := mul_le_mul_of_nonneg_left v3.2 (by linarith : 0 ≤ n - 1 / 2)
  have m3 := mul_le_mul_of_nonneg_left v2.1 (by linarith : 0 ≤ n - 1 / 3)
  have m4 := mul_le_mul_of_nonneg_left v1.2 (by linarith : 0 ≤ n - 1 / 2)
  constructor
  · linarith
  · linarith

end FHTZeros
