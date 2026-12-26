import FHTZeros.Definitions

/-!
# One bound for all n at once

`Geo F` says that F is ≥ 0 and logarithmically convex on 0 < n < 1. The power y^n has this property,
products, sums and integrals keep it. So all nested positive integrals of the chain have it. Then a
value of F between two points lies below the chord (`Geo.chord`), and the same inequality read the
other way round gives a lower bound (`Geo.below_right`, `Geo.below_left`). Values at a few rational
n therefore bound F for all n in between. No cover by small intervals of n enters the integrals.
-/

namespace FHTZeros
open Set MeasureTheory Filter Topology FHTNum
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-- F ≥ 0 and F(p a + q b) ≤ F(a)^p F(b)^q for a, b in (0, 1) and weights p + q = 1. -/
def Geo (F : ℝ → ℝ) : Prop := (∀ n, 0 < n → n < 1 → 0 ≤ F n) ∧
  ∀ a b p q : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → 0 ≤ p → 0 ≤ q → p + q = 1 →
    F (p * a + q * b) ≤ F a ^ p * F b ^ q

theorem mix_mem {a b p q : ℝ} (a0 : 0 < a) (a1 : a < 1) (b0 : 0 < b) (b1 : b < 1) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (h : p + q = 1) : 0 < p * a + q * b ∧ p * a + q * b < 1 := by
  have e : q = 1 - p := by linarith
  subst e
  rcases hp.eq_or_lt with z | z
  · rw [← z]
    constructor <;> linarith
  · have m1 := mul_pos z a0
    have m2 := mul_pos z (by linarith : 0 < 1 - a)
    have m3 := mul_nonneg hq b0.le
    have m4 := mul_nonneg hq (by linarith : 0 ≤ 1 - b)
    constructor <;> linarith

theorem Geo.congr {F G : ℝ → ℝ} (hF : Geo F) (h : ∀ n, 0 < n → n < 1 → G n = F n) : Geo G := by
  refine ⟨fun n n0 n1 => ?_, fun a b p q a0 a1 b0 b1 hp hq s => ?_⟩
  · rw [h n n0 n1]
    exact hF.1 n n0 n1
  · obtain ⟨m0, m1⟩ := mix_mem a0 a1 b0 b1 hp hq s
    rw [h _ m0 m1, h a a0 a1, h b b0 b1]
    exact hF.2 a b p q a0 a1 b0 b1 hp hq s

theorem geo_const {c : ℝ} (hc : 0 ≤ c) : Geo fun _ => c := by
  refine ⟨fun _ _ _ => hc, fun a b p q _ _ _ _ hp hq s => ?_⟩
  have e : c ^ p * c ^ q = c := by
    rw [← Real.rpow_add_of_nonneg hc hp hq, s, Real.rpow_one]
  exact e.ge

theorem geo_rpow {y : ℝ} (hy : 0 ≤ y) : Geo fun n => y ^ n := by
  refine ⟨fun n _ _ => Real.rpow_nonneg hy n, fun a b p q a0 _ b0 _ hp hq _ => ?_⟩
  show y ^ (p * a + q * b) ≤ (y ^ a) ^ p * (y ^ b) ^ q
  rw [← Real.rpow_mul hy, ← Real.rpow_mul hy, mul_comm p a, mul_comm q b]
  exact le_of_eq (Real.rpow_add_of_nonneg hy (mul_nonneg a0.le hp) (mul_nonneg b0.le hq))

theorem Geo.mul {F G : ℝ → ℝ} (hF : Geo F) (hG : Geo G) : Geo fun n => F n * G n := by
  refine ⟨fun n n0 n1 => mul_nonneg (hF.1 n n0 n1) (hG.1 n n0 n1),
    fun a b p q a0 a1 b0 b1 hp hq s => ?_⟩
  obtain ⟨m0, m1⟩ := mix_mem a0 a1 b0 b1 hp hq s
  have fa := hF.1 a a0 a1
  have fb := hF.1 b b0 b1
  have ga := hG.1 a a0 a1
  have gb := hG.1 b b0 b1
  have h := mul_le_mul (hF.2 a b p q a0 a1 b0 b1 hp hq s) (hG.2 a b p q a0 a1 b0 b1 hp hq s)
    (hG.1 _ m0 m1) (mul_nonneg (Real.rpow_nonneg fa p) (Real.rpow_nonneg fb q))
  show F (p * a + q * b) * G (p * a + q * b) ≤ (F a * G a) ^ p * (F b * G b) ^ q
  rw [Real.mul_rpow fa ga, Real.mul_rpow fb gb]
  refine h.trans (le_of_eq ?_)
  ring

/-- The weighted inequality of the means, scaled to A and B. -/
theorem weigh {A B a b p q : ℝ} (hA : 0 < A) (hB : 0 < B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (s : p + q = 1) :
    a ^ p * b ^ q ≤ A ^ p * B ^ q * (p * (a / A) + q * (b / B)) := by
  have ua : 0 ≤ a / A := div_nonneg ha hA.le
  have ub : 0 ≤ b / B := div_nonneg hb hB.le
  have g := Real.geom_mean_le_arith_mean2_weighted hp hq ua ub s
  have ea : a ^ p = A ^ p * (a / A) ^ p := by
    rw [← Real.mul_rpow hA.le ua, mul_div_cancel₀ _ hA.ne']
  have eb : b ^ q = B ^ q * (b / B) ^ q := by
    rw [← Real.mul_rpow hB.le ub, mul_div_cancel₀ _ hB.ne']
  have w : 0 ≤ A ^ p * B ^ q := mul_nonneg (Real.rpow_nonneg hA.le p) (Real.rpow_nonneg hB.le q)
  have m := mul_le_mul_of_nonneg_left g w
  rw [ea, eb]
  refine le_trans (le_of_eq ?_) m
  ring

/-- The shares of A in A + e and of B in B + e have a weighted mean ≤ 1. -/
theorem shares {A B e p q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 < e) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (s : p + q = 1) : p * (A / (A + e)) + q * (B / (B + e)) ≤ 1 := by
  have a : A / (A + e) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have b : B / (B + e) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have m1 := mul_le_mul_of_nonneg_left a hp
  have m2 := mul_le_mul_of_nonneg_left b hq
  linarith

/-- The small number e may be dropped. -/
theorem drop_small {A B I p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ e : ℝ, 0 < e → I ≤ (A + e) ^ p * (B + e) ^ q) : I ≤ A ^ p * B ^ q := by
  have c1 : Continuous fun e : ℝ => (A + e) ^ p :=
    (Real.continuous_rpow_const hp).comp (continuous_const.add continuous_id)
  have c2 : Continuous fun e : ℝ => (B + e) ^ q :=
    (Real.continuous_rpow_const hq).comp (continuous_const.add continuous_id)
  have c : Continuous fun e : ℝ => (A + e) ^ p * (B + e) ^ q := c1.mul c2
  have l : Tendsto (fun e : ℝ => (A + e) ^ p * (B + e) ^ q) (𝓝[>] (0 : ℝ))
      (𝓝 ((A + 0) ^ p * (B + 0) ^ q)) := (c.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [add_zero, add_zero] at l
  refine ge_of_tendsto l ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  exact h e (mem_Ioi.mp he)

theorem Geo.add {F G : ℝ → ℝ} (hF : Geo F) (hG : Geo G) : Geo fun n => F n + G n := by
  refine ⟨fun n n0 n1 => add_nonneg (hF.1 n n0 n1) (hG.1 n n0 n1),
    fun a b p q a0 a1 b0 b1 hp hq s => ?_⟩
  have fa := hF.1 a a0 a1
  have fb := hF.1 b b0 b1
  have ga := hG.1 a a0 a1
  have gb := hG.1 b b0 b1
  show F (p * a + q * b) + G (p * a + q * b) ≤ (F a + G a) ^ p * (F b + G b) ^ q
  refine drop_small hp hq fun e he => ?_
  have A0 : 0 < F a + G a + e := by linarith
  have B0 : 0 < F b + G b + e := by linarith
  have w := mul_nonneg (Real.rpow_nonneg A0.le p) (Real.rpow_nonneg B0.le q)
  have x := (hF.2 a b p q a0 a1 b0 b1 hp hq s).trans (weigh A0 B0 fa fb hp hq s)
  have y := (hG.2 a b p q a0 a1 b0 b1 hp hq s).trans (weigh A0 B0 ga gb hp hq s)
  have z := mul_le_mul_of_nonneg_left
    (shares (add_nonneg fa ga) (add_nonneg fb gb) he hp hq s) w
  rw [mul_one] at z
  refine (add_le_add x y).trans (le_trans (le_of_eq ?_) z)
  rw [add_div, add_div]
  ring

/-- **Integrals keep logarithmic convexity** (Hölder's inequality). -/
theorem Geo.integral {S : Set ℝ} {f : ℝ → ℝ → ℝ} (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, Geo fun n => f n x) (hi : ∀ n, 0 < n → n < 1 → IntegrableOn (f n) S) :
    Geo fun n => ∫ x in S, f n x := by
  have nn : ∀ n, 0 < n → n < 1 → 0 ≤ ∫ x in S, f n x := fun n n0 n1 =>
    setIntegral_nonneg hS fun x hx => (hf x hx).1 n n0 n1
  refine ⟨nn, fun a b p q a0 a1 b0 b1 hp hq s => ?_⟩
  obtain ⟨m0, m1⟩ := mix_mem a0 a1 b0 b1 hp hq s
  have A := nn a a0 a1
  have B := nn b b0 b1
  show ∫ x in S, f (p * a + q * b) x ≤ (∫ x in S, f a x) ^ p * (∫ x in S, f b x) ^ q
  refine drop_small hp hq fun e he => ?_
  have A0 : 0 < (∫ x in S, f a x) + e := by linarith
  have B0 : 0 < (∫ x in S, f b x) + e := by linarith
  have w := mul_nonneg (Real.rpow_nonneg A0.le p) (Real.rpow_nonneg B0.le q)
  have z := mul_le_mul_of_nonneg_left (shares A B he hp hq s) w
  rw [mul_one] at z
  generalize hA' : (∫ x in S, f a x) + e = A' at A0 w z ⊢
  generalize hB' : (∫ x in S, f b x) + e = B' at B0 w z ⊢
  have ia : IntegrableOn (fun x => A' ^ p * B' ^ q * (p / A') * f a x) S :=
    Integrable.const_mul (hi a a0 a1) _
  have ib : IntegrableOn (fun x => A' ^ p * B' ^ q * (q / B') * f b x) S :=
    Integrable.const_mul (hi b b0 b1) _
  have le : ∫ x in S, f (p * a + q * b) x ≤
      ∫ x in S, (A' ^ p * B' ^ q * (p / A') * f a x + A' ^ p * B' ^ q * (q / B') * f b x) := by
    refine setIntegral_mono_on (hi _ m0 m1) (Integrable.add ia ib) hS fun x hx => ?_
    have g := hf x hx
    have y := (g.2 a b p q a0 a1 b0 b1 hp hq s).trans
      (weigh A0 B0 (g.1 a a0 a1) (g.1 b b0 b1) hp hq s)
    refine le_trans y (le_of_eq ?_)
    ring
  rw [integral_add ia ib, integral_const_mul, integral_const_mul] at le
  refine le.trans (le_trans (le_of_eq ?_) z)
  ring

/-! ### Bounds between and beside points -/

/-- Between two points F lies below the chord. -/
theorem Geo.chord {F : ℝ → ℝ} (hF : Geo F) {a b n : ℝ} (a0 : 0 < a) (b1 : b < 1) (ab : a < b)
    (an : a ≤ n) (nb : n ≤ b) : (b - a) * F n ≤ (b - n) * F a + (n - a) * F b := by
  have d : 0 < b - a := by linarith
  have a1 : a < 1 := by linarith
  have b0 : 0 < b := by linarith
  have hp : 0 ≤ (b - n) / (b - a) := div_nonneg (by linarith) d.le
  have hq : 0 ≤ (n - a) / (b - a) := div_nonneg (by linarith) d.le
  have s : (b - n) / (b - a) + (n - a) / (b - a) = 1 := by
    rw [← add_div, show b - n + (n - a) = b - a by ring, div_self d.ne']
  have e : (b - n) / (b - a) * a + (n - a) / (b - a) * b = n := by
    have h : (b - n) / (b - a) * a + (n - a) / (b - a) * b = n * (b - a) / (b - a) := by ring
    rw [h, mul_div_assoc, div_self d.ne', mul_one]
  have g := (hF.2 a b _ _ a0 a1 b0 b1 hp hq s).trans
    (Real.geom_mean_le_arith_mean2_weighted hp hq (hF.1 a a0 a1) (hF.1 b b0 b1) s)
  rw [e] at g
  have m := mul_le_mul_of_nonneg_left g d.le
  refine m.trans (le_of_eq ?_)
  have h1 : (b - a) * ((b - n) / (b - a)) = b - n := mul_div_cancel₀ _ d.ne'
  have h2 : (b - a) * ((n - a) / (b - a)) = n - a := mul_div_cancel₀ _ d.ne'
  linear_combination F a * h1 + F b * h2

/-- To the right of b the line through a and b is a lower bound. -/
theorem Geo.below_right {F : ℝ → ℝ} (hF : Geo F) {a b n : ℝ} (a0 : 0 < a) (n1 : n < 1)
    (ab : a < b) (bn : b ≤ n) : (n - a) * F b - (n - b) * F a ≤ (b - a) * F n := by
  have h := hF.chord a0 n1 (ab.trans_le bn) ab.le bn
  linarith

/-- To the left of b the line through b and c is a lower bound. -/
theorem Geo.below_left {F : ℝ → ℝ} (hF : Geo F) {n b c : ℝ} (n0 : 0 < n) (c1 : c < 1)
    (nb : n ≤ b) (bc : b < c) : (c - n) * F b - (b - n) * F c ≤ (c - b) * F n := by
  have h := hF.chord n0 c1 (nb.trans_lt bc) nb bc.le
  linarith

end FHTZeros
