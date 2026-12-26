import FHTZeros.Phases

/-!
# D₅ is a sum of six cosines

The additional letter is τ^(3n+2). For every real quantity Q of the chain, Q̃ is its first variation
under τ^n → τ^n + ε τ^(3n+2), written out as integrals by the product rule; no derivative in ε is
taken. The letter τ^n occurs in the chain with the factor ρ = e^(−iπn/2) only, so the integrand of
D₅ is, for every n between 0 and 1,

  cos 5πn · 4 Ĩ₁ e a² + cos 4πn · 4 K² K̃ e a² + cos 3πn · (8 I₁ e a ã + K̃ X)
    + cos 2πn · (4 K³ e a ã + 2 K² K̃ e a²) + cos πn · K X̃ − t̃l     (`d_five_phases`).
-/

namespace FHTZeros
open Set MeasureTheory FHTNum
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

variable {n t : ℝ}

/-! ### Tail, lag and the two waves with an additional letter -/

/-- e^(2t) ∫_t^∞ e^(−2y) f. -/
noncomputable def Tl (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (2 * t) * ((∫ y in Ioi (0 : ℝ), ex y * f y) - ∫ y in (0 : ℝ)..t, ex y * f y)

/-- e^(−2t) ∫₀^t e^(2y) f. -/
noncomputable def Lg (f : ℝ → ℝ) (t : ℝ) : ℝ := ex t * ∫ y in (0 : ℝ)..t, Real.exp (2 * y) * f y

theorem Tl_po {f : ℝ → ℝ} (hf : Po f) : Po (Tl f) := hf.tail
theorem Lg_po {f : ℝ → ℝ} (hf : Po f) : Po (Lg f) := hf.lag
theorem Tl_der {f : ℝ → ℝ} (hf : Po f) (t : ℝ) : HasDerivAt (Tl f) (2 * Tl f t - f t) t :=
  lead_deriv hf.1 _ t
theorem Lg_der {f : ℝ → ℝ} (hf : Po f) (t : ℝ) : HasDerivAt (Lg f) (f t - 2 * Lg f t) t :=
  lag_deriv hf.1 t
theorem Lg_zero (f : ℝ → ℝ) : Lg f 0 = 0 := by simp [Lg]
theorem Tl_zero (f : ℝ → ℝ) : Tl f 0 = ∫ y in Ioi (0 : ℝ), ex y * f y := by simp [Tl]

/-- The tail of 2 f − f' is f. -/
theorem Tl_of {f g : ℝ → ℝ} (hf : Po f) (hg : Po g)
    (hd : ∀ t, HasDerivAt f (2 * f t - g t) t) (t : ℝ) : Tl g t = f t := by
  have h := ftc_tail (f := fun t => -1 * f t) (g := g) (hf.smul _) hg
    (fun s => ((hd s).const_mul _).congr_deriv (by ring)) t
  unfold Tl
  rw [h]
  ring

/-- The lag of e^(−2y) f is e^(−2t) ∫₀^t f. -/
theorem Lg_ex (f : ℝ → ℝ) (t : ℝ) : Lg (fun y => ex y * f y) t = ex t * ∫ y in (0 : ℝ)..t, f y := by
  unfold Lg
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  show Real.exp (2 * y) * (ex y * f y) = f y
  linear_combination (f y) * ex_mul_exp y

/-- A complex function on [0, ∞) whose real and imaginary parts grow polynomially. -/
def PoC (z : ℝ → ℂ) : Prop :=
  ∃ f g : ℝ → ℝ, Po f ∧ Po g ∧ ∀ s, 0 ≤ s → z s = (f s : ℂ) + (g s : ℂ) * Complex.I

theorem PoC.congr {z w : ℝ → ℂ} (h : PoC z) (e : ∀ s, 0 ≤ s → w s = z s) : PoC w := by
  obtain ⟨f, g, hf, hg, k⟩ := h
  exact ⟨f, g, hf, hg, fun s hs => (e s hs).trans (k s hs)⟩

theorem PoC.real {f : ℝ → ℝ} (hf : Po f) : PoC fun s => (f s : ℂ) :=
  ⟨f, fun _ => 0, hf, Po.const 0, fun s _ => by simp⟩

theorem PoC.const (c : ℂ) : PoC fun _ => c :=
  ⟨fun _ => c.re, fun _ => c.im, Po.const _, Po.const _, fun _ _ => (Complex.re_add_im c).symm⟩

theorem PoC.add {z w : ℝ → ℂ} (hz : PoC z) (hw : PoC w) : PoC fun s => z s + w s := by
  obtain ⟨f, g, hf, hg, k⟩ := hz
  obtain ⟨f', g', hf', hg', k'⟩ := hw
  refine ⟨_, _, hf.add hf', hg.add hg', fun s hs => ?_⟩
  beta_reduce
  rw [k s hs, k' s hs]
  push_cast
  ring

theorem PoC.mul {z w : ℝ → ℂ} (hz : PoC z) (hw : PoC w) : PoC fun s => z s * w s := by
  obtain ⟨f, g, hf, hg, k⟩ := hz
  obtain ⟨f', g', hf', hg', k'⟩ := hw
  refine ⟨_, _, (hf.mul hf').sub (hg.mul hg'), (hf.mul hg').add (hg.mul hf'), fun s hs => ?_⟩
  beta_reduce
  rw [k s hs, k' s hs]
  push_cast
  linear_combination ((g s : ℂ) * (g' s : ℂ)) * Complex.I_sq

theorem PoC.tail_int {z : ℝ → ℂ} (hz : PoC z) (ht : 0 ≤ t) :
    IntegrableOn (fun x : ℝ => (ex x : ℂ) * z (t + x)) (Ioi 0) := by
  obtain ⟨f, g, hf, hg, k⟩ := hz
  have i1 := (FHTNum.tail_int hf ht).ofReal (𝕜 := ℂ)
  have i2 := ((FHTNum.tail_int hg ht).ofReal (𝕜 := ℂ)).mul_const Complex.I
  refine (i1.add i2).congr ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
  show ((ex x * f (t + x) : ℝ) : ℂ) + ((ex x * g (t + x) : ℝ) : ℂ) * Complex.I =
    (ex x : ℂ) * z (t + x)
  rw [k (t + x) (by linarith [mem_Ioi.mp hx])]
  push_cast
  ring

theorem PoC.lag_int {z : ℝ → ℂ} (hz : PoC z) (ht : 0 ≤ t) :
    IntervalIntegrable (fun y : ℝ => (Real.exp (2 * y) : ℂ) * z y) volume 0 t := by
  obtain ⟨f, g, hf, hg, k⟩ := hz
  have c1 := Complex.continuous_ofReal.comp hf.1
  have c2 := Complex.continuous_ofReal.comp hg.1
  have c : Continuous fun y : ℝ => (Real.exp (2 * y) : ℂ) *
      ((f y : ℂ) + (g y : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun y : ℝ => Real.exp (2 * y))).mul
      (c1.add (c2.mul continuous_const))
  refine (c.intervalIntegrable 0 t).congr fun y hy => ?_
  rw [uIoc_of_le ht] at hy
  show _ = (Real.exp (2 * y) : ℂ) * z y
  rw [k y hy.1.le]

/-- The tail of a sum of real functions with complex coefficients. -/
theorem tail_sum {m : ℕ} (c : Fin m → ℂ) (g : Fin m → ℝ → ℝ) (hg : ∀ k, Po (g k)) (ht : 0 ≤ t) :
    ∫ x in Ioi (0 : ℝ), (ex x : ℂ) * ∑ k, c k * (g k (t + x) : ℂ) = ∑ k, c k * (Tl (g k) t : ℂ) := by
  have e : ∀ x : ℝ, (ex x : ℂ) * ∑ k, c k * (g k (t + x) : ℂ) =
      ∑ k, c k * ((ex x * g k (t + x) : ℝ) : ℂ) := fun x => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  simp only [e]
  have i : ∀ k ∈ Finset.univ, Integrable (fun x : ℝ => c k * ((ex x * g k (t + x) : ℝ) : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) := fun k _ =>
    Integrable.const_mul (Integrable.ofReal (FHTNum.tail_int (hg k) ht)) (c k)
  rw [integral_finsetSum _ i]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_complex_ofReal, tail_eq (hg k) ht]
  rfl

theorem lag_sum {m : ℕ} (c : Fin m → ℂ) (g : Fin m → ℝ → ℝ) (hg : ∀ k, Po (g k)) :
    (ex t : ℂ) * ∫ y in (0 : ℝ)..t, (Real.exp (2 * y) : ℂ) * ∑ k, c k * (g k y : ℂ) =
      ∑ k, c k * (Lg (g k) t : ℂ) := by
  have e : ∀ y : ℝ, (Real.exp (2 * y) : ℂ) * ∑ k, c k * (g k y : ℂ) =
      ∑ k, c k * ((Real.exp (2 * y) * g k y : ℝ) : ℂ) := fun y => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  simp only [e]
  have ce : ∀ k, Continuous fun y => Real.exp (2 * y) * g k y := fun k =>
    Continuous.mul (by fun_prop) (hg k).1
  have i : ∀ k ∈ Finset.univ, IntervalIntegrable
      (fun y : ℝ => c k * ((Real.exp (2 * y) * g k y : ℝ) : ℂ)) volume 0 t := fun k _ =>
    (continuous_const.mul (Complex.continuous_ofReal.comp (ce k))).intervalIntegrable 0 t
  rw [intervalIntegral.integral_finsetSum i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  unfold Lg
  push_cast
  ring

/-- The additional letter τ^(3n+2). -/
noncomputable def qn (n t : ℝ) : ℝ := t ^ (3 * n + 2)

theorem qn_po (h0 : 0 < n) (h1 : n < 1) : Po (qn n) :=
  ⟨Real.continuous_rpow_const (by linarith), 1, 5, zero_le_one, fun t ht => by
    unfold qn
    rw [abs_of_nonneg (Real.rpow_nonneg ht _), one_mul]
    have a := Real.rpow_le_rpow ht (by linarith : t ≤ 1 + t) (by linarith : 0 ≤ 3 * n + 2)
    have b := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + t)
      (by push_cast; linarith : 3 * n + 2 ≤ ((5 : ℕ) : ℝ))
    rw [Real.rpow_natCast] at b
    exact a.trans b⟩

/-- The variation of a wave from the late vacuum. -/
theorem var_out (h0 : 0 < n) (h1 : n < 1) {z v : ℝ → ℂ} (hz : PoC z) (hv : PoC v) {m : ℕ}
    (c : Fin m → ℂ) (g : Fin m → ℝ → ℝ) (hg : ∀ k, Po (g k))
    (e : ∀ s, 0 ≤ s → 2 * rot n * (((s ^ n : ℝ) : ℂ) * v s) -
      2 * rot n ^ 3 * ((qn n s : ℂ) * z s) = ∑ k, c k * (g k s : ℂ)) (ht : 0 ≤ t) :
    waveOut n v t + letterOut n z t = ∑ k, c k * (Tl (g k) t : ℂ) := by
  have i1 := (((PoC.real (p_po h0 h1)).mul hv).tail_int ht).const_mul (2 * rot n)
  have i2 := (((PoC.real (qn_po h0 h1)).mul hz).tail_int ht).const_mul (2 * rot n ^ 3)
  rw [← tail_sum c g hg ht]
  have a1 : waveOut n v t = ∫ x in Ioi (0 : ℝ),
      2 * rot n * ((ex x : ℂ) * ((((t + x) ^ n : ℝ) : ℂ) * v (t + x))) := by
    rw [integral_const_mul]
    unfold waveOut
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show ((Real.exp (-(2 * x)) * (t + x) ^ n : ℝ) : ℂ) * v (t + x) = _
    rw [show Real.exp (-(2 * x)) = ex x from rfl]
    push_cast
    ring
  have a2 : letterOut n z t = -∫ x in Ioi (0 : ℝ),
      2 * rot n ^ 3 * ((ex x : ℂ) * ((qn n (t + x) : ℂ) * z (t + x))) := by
    rw [integral_const_mul]
    unfold letterOut
    rw [neg_mul]
    congr 2
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show ((Real.exp (-(2 * x)) * (t + x) ^ (3 * n + 2) : ℝ) : ℂ) * z (t + x) = _
    rw [show Real.exp (-(2 * x)) = ex x from rfl]
    unfold qn
    push_cast
    ring
  rw [a1, a2, ← sub_eq_add_neg, ← integral_sub i1 i2]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have k := e (t + x) (by linarith [mem_Ioi.mp hx])
  show 2 * rot n * ((ex x : ℂ) * ((((t + x) ^ n : ℝ) : ℂ) * v (t + x))) -
    2 * rot n ^ 3 * ((ex x : ℂ) * ((qn n (t + x) : ℂ) * z (t + x))) = _
  rw [← k]
  ring

/-- The variation of a continued wave. -/
theorem var_in (h0 : 0 < n) (h1 : n < 1) {z v : ℝ → ℂ} (hz : PoC z) (hv : PoC v) (u : ℂ) {m : ℕ}
    (c : Fin m → ℂ) (g : Fin m → ℝ → ℝ) (hg : ∀ k, Po (g k))
    (e : ∀ s, 0 ≤ s → 2 * rot n * (((s ^ n : ℝ) : ℂ) * v s) -
      2 * rot n ^ 3 * ((qn n s : ℂ) * z s) = ∑ k, c k * (g k s : ℂ)) (ht : 0 ≤ t) :
    waveIn n u v t + letterIn n z t =
      (ex t : ℂ) * starRingEnd ℂ u + ∑ k, c k * (Lg (g k) t : ℂ) := by
  have i1 := (((PoC.real (p_po h0 h1)).mul hv).lag_int ht).const_mul (2 * rot n)
  have i2 := (((PoC.real (qn_po h0 h1)).mul hz).lag_int ht).const_mul (2 * rot n ^ 3)
  rw [← lag_sum c g hg]
  have a1 : 2 * rot n * ∫ y in (0 : ℝ)..t, ((Real.exp (2 * y) * y ^ n : ℝ) : ℂ) * v y =
      ∫ y in (0 : ℝ)..t, 2 * rot n * ((Real.exp (2 * y) : ℂ) * (((y ^ n : ℝ) : ℂ) * v y)) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    show ((Real.exp (2 * y) * y ^ n : ℝ) : ℂ) * v y = _
    rw [Complex.ofReal_mul, mul_assoc]
  have a2 : 2 * rot n ^ 3 * ∫ y in (0 : ℝ)..t,
      ((Real.exp (2 * y) * y ^ (3 * n + 2) : ℝ) : ℂ) * z y =
      ∫ y in (0 : ℝ)..t, 2 * rot n ^ 3 * ((Real.exp (2 * y) : ℂ) * ((qn n y : ℂ) * z y)) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    show ((Real.exp (2 * y) * y ^ (3 * n + 2) : ℝ) : ℂ) * z y = _
    rw [Complex.ofReal_mul, mul_assoc]
    rfl
  have a3 : ∫ y in (0 : ℝ)..t, (Real.exp (2 * y) : ℂ) * ∑ k, c k * (g k y : ℂ) =
      (∫ y in (0 : ℝ)..t, 2 * rot n * ((Real.exp (2 * y) : ℂ) * (((y ^ n : ℝ) : ℂ) * v y))) -
      ∫ y in (0 : ℝ)..t, 2 * rot n ^ 3 * ((Real.exp (2 * y) : ℂ) * ((qn n y : ℂ) * z y)) := by
    rw [← intervalIntegral.integral_sub i1 i2]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le ht] at hy
    show (Real.exp (2 * y) : ℂ) * ∑ k, c k * (g k y : ℂ) = _
    rw [← e y hy.1]
    ring
  rw [a3, ← a1, ← a2]
  unfold waveIn letterIn
  rw [show Real.exp (-(2 * t)) = ex t from rfl]
  ring

/-! ### The variations of the real functions -/

noncomputable def avv (n : ℝ) : ℝ → ℝ := Tl (qn n)
noncomputable def Bgv (n : ℝ) : ℝ → ℝ := Lg (qn n)
noncomputable def Kgv (n : ℝ) : ℝ := ∫ y in Ioi (0 : ℝ), ex y * qn n y
noncomputable def pabv (n t : ℝ) : ℝ :=
  qn n t * av n t * Bg n t + t ^ n * avv n t * Bg n t + t ^ n * av n t * Bgv n t
noncomputable def intBv (n : ℝ) : ℝ := ∫ y in Ioi (0 : ℝ), ex y * pabv n y
noncomputable def leadv (n : ℝ) : ℝ → ℝ := Tl (pabv n)
noncomputable def laggv (n : ℝ) : ℝ → ℝ := Lg (pabv n)
noncomputable def pav (n t : ℝ) : ℝ := t ^ n * avv n t + qn n t * av n t
noncomputable def midv (n t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, pav n y
noncomputable def cThreev (n t : ℝ) : ℝ :=
  qn n t * (-8 * (av n t * lagg n t) + -8 * (lead n t * Bg n t) + 4 * (av n t ^ 2 * Bg n t ^ 2)) +
  t ^ n * (-8 * (avv n t * lagg n t + av n t * laggv n t) +
    -8 * (leadv n t * Bg n t + lead n t * Bgv n t) +
    8 * (av n t * avv n t * Bg n t ^ 2 + av n t ^ 2 * Bg n t * Bgv n t))
noncomputable def tlv (n : ℝ) : ℝ → ℝ := Tl (cThreev n)

/-- X = 4 e a² mid + 8 e a lead − 4 e a³ b. -/
noncomputable def xx (n t : ℝ) : ℝ := 4 * (ex t * av n t ^ 2 * mid n t) +
  8 * (ex t * av n t * lead n t) - 4 * (ex t * av n t ^ 3 * Bg n t)
noncomputable def xxv (n t : ℝ) : ℝ :=
  8 * (ex t * av n t * avv n t * mid n t) + 4 * (ex t * av n t ^ 2 * midv n t) +
  8 * (ex t * avv n t * lead n t) + 8 * (ex t * av n t * leadv n t) -
  12 * (ex t * av n t ^ 2 * avv n t * Bg n t) - 4 * (ex t * av n t ^ 3 * Bgv n t)
/-- The variation of `cTwo`. -/
noncomputable def cTwov (n t : ℝ) : ℝ :=
  qn n t * (-8 * (ex t * (av n t * mid n t)) + 4 * (ex t * (av n t ^ 2 * Bg n t)) +
    -8 * (ex t * lead n t)) +
  t ^ n * (-8 * (ex t * (avv n t * mid n t + av n t * midv n t)) +
    4 * (ex t * (2 * av n t * avv n t * Bg n t + av n t ^ 2 * Bgv n t)) + -8 * (ex t * leadv n t))

theorem avv_po (h0 : 0 < n) (h1 : n < 1) : Po (avv n) := Tl_po (qn_po h0 h1)
theorem Bgv_po (h0 : 0 < n) (h1 : n < 1) : Po (Bgv n) := Lg_po (qn_po h0 h1)
theorem pabv_po (h0 : 0 < n) (h1 : n < 1) : Po (pabv n) := by
  have p := p_po h0 h1
  have q := qn_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have a2 := avv_po h0 h1
  have b2 := Bgv_po h0 h1
  unfold pabv
  po
theorem leadv_po (h0 : 0 < n) (h1 : n < 1) : Po (leadv n) := Tl_po (pabv_po h0 h1)
theorem laggv_po (h0 : 0 < n) (h1 : n < 1) : Po (laggv n) := Lg_po (pabv_po h0 h1)
theorem pav_po (h0 : 0 < n) (h1 : n < 1) : Po (pav n) :=
  ((p_po h0 h1).mul (avv_po h0 h1)).add ((qn_po h0 h1).mul (av_po h0 h1))
theorem midv_po (h0 : 0 < n) (h1 : n < 1) : Po (midv n) := (pav_po h0 h1).prim

theorem cThreev_po (h0 : 0 < n) (h1 : n < 1) : Po (cThreev n) := by
  have p := p_po h0 h1
  have q := qn_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have a2 := avv_po h0 h1
  have b2 := Bgv_po h0 h1
  have l := lead_po h0 h1
  have l2 := leadv_po h0 h1
  have g := lagg_po h0 h1
  have g2 := laggv_po h0 h1
  unfold cThreev
  po
theorem tlv_po (h0 : 0 < n) (h1 : n < 1) : Po (tlv n) := Tl_po (cThreev_po h0 h1)

theorem cTwov_po (h0 : 0 < n) (h1 : n < 1) : Po (cTwov n) := by
  have p := p_po h0 h1
  have q := qn_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have a2 := avv_po h0 h1
  have b2 := Bgv_po h0 h1
  have m := mid_po h0 h1
  have m2 := midv_po h0 h1
  have l := lead_po h0 h1
  have l2 := leadv_po h0 h1
  have x := Po.expo
  unfold cTwov
  po

theorem avv_der (h0 : 0 < n) (h1 : n < 1) (t : ℝ) :
    HasDerivAt (avv n) (2 * avv n t - qn n t) t := Tl_der (qn_po h0 h1) t
theorem Bgv_der (h0 : 0 < n) (h1 : n < 1) (t : ℝ) :
    HasDerivAt (Bgv n) (qn n t - 2 * Bgv n t) t := Lg_der (qn_po h0 h1) t
theorem leadv_der (h0 : 0 < n) (h1 : n < 1) (t : ℝ) :
    HasDerivAt (leadv n) (2 * leadv n t - pabv n t) t := Tl_der (pabv_po h0 h1) t
theorem midv_der (h0 : 0 < n) (h1 : n < 1) (t : ℝ) : HasDerivAt (midv n) (pav n t) t :=
  prim_deriv (pav_po h0 h1).1 t

theorem avv_zero : avv n 0 = Kgv n := Tl_zero _
theorem leadv_zero : leadv n 0 = intBv n := Tl_zero _

/-! ### The chain of the variation, orders 1 and 3 -/

theorem poc_neg : PoC zeroZ := PoC.const (-1)

theorem zeroWv_real (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) :
    zeroWv n t = 2 * rot n ^ 3 * (avv n t : ℂ) := by
  have z : waveOut n (fun _ => 0) t = 0 := by simp [waveOut]
  have h := var_out h0 h1 poc_neg (PoC.const 0) (m := 1) ![2 * rot n ^ 3] ![qn n]
    (by simpa using qn_po h0 h1) (fun s _ => by simp [zeroZ]) ht
  rw [z, zero_add, Fin.sum_univ_one] at h
  exact h

theorem zeroSv_real (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) :
    zeroSv n t = 2 * rotI n ^ 3 * ((Kgv n * ex t : ℝ) : ℂ) + 2 * rot n ^ 3 * (Bgv n t : ℂ) := by
  have h := var_in h0 h1 poc_neg (PoC.const 0) (zeroWv n 0) (m := 1) ![2 * rot n ^ 3] ![qn n]
    (by simpa using qn_po h0 h1) (fun s _ => by simp [zeroZ]) ht
  have g : zeroSv n t = waveIn n (zeroWv n 0) (fun _ => 0) t + letterIn n zeroZ t := rfl
  rw [g, h, zeroWv_real h0 h1 le_rfl, avv_zero]
  simp only [map_mul, map_pow, Complex.conj_ofReal, map_ofNat, ← rotI_eq]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero]
  rw [show Lg (qn n) t = Bgv n t from rfl]
  push_cast
  ring

theorem oneZv_real (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) : oneZv n t =
    rotI n ^ 2 * ((-2 * Kgv n * (ex t * av n t) : ℝ) : ℂ) +
    rot n ^ 2 * ((-2 * Kg n * (ex t * avv n t) : ℝ) : ℂ) +
    rot n ^ 4 * ((-2 * (avv n t * Bg n t + av n t * Bgv n t) : ℝ) : ℂ) := by
  have g : oneZv n t = (zeroWv n t * zeroS n t + zeroW n t * zeroSv n t) / 2 := rfl
  rw [g, zeroWv_real h0 h1 ht, zeroSv_real h0 h1 ht, zeroW_eq, zeroS_eq, ← av_eq h0 h1 ht,
    show Cg n t = ex t * Kg n from rfl, rotI_inv]
  have r := rot_ne (n := n)
  push_cast
  field_simp
  ring

theorem oneZ_poc (h0 : 0 < n) (h1 : n < 1) : PoC (oneZ n) := by
  have a := av_po h0 h1
  have b := b_po h0 h1
  have x := Po.expo
  refine PoC.congr (((PoC.real (f := fun t => 2 * Kg n * (ex t * av n t)) (by po))).add
    ((PoC.const (rot n ^ 2)).mul (PoC.real (f := fun t => 2 * (av n t * Bg n t)) (by po))))
    fun s hs => oneZ_real h0 h1 hs

theorem oneZv_poc (h0 : 0 < n) (h1 : n < 1) : PoC (oneZv n) := by
  have a := av_po h0 h1
  have b := b_po h0 h1
  have a2 := avv_po h0 h1
  have b2 := Bgv_po h0 h1
  have x := Po.expo
  refine PoC.congr ((((PoC.const (rotI n ^ 2)).mul
    (PoC.real (f := fun t => -2 * Kgv n * (ex t * av n t)) (by po))).add
    ((PoC.const (rot n ^ 2)).mul
      (PoC.real (f := fun t => -2 * Kg n * (ex t * avv n t)) (by po)))).add
    ((PoC.const (rot n ^ 4)).mul
      (PoC.real (f := fun t => -2 * (avv n t * Bg n t + av n t * Bgv n t)) (by po))))
    fun s hs => oneZv_real h0 h1 hs

/-- The three real functions in the letters of order 3. -/
theorem one_split (h0 : 0 < n) (h1 : n < 1) (s : ℝ) (hs : 0 ≤ s) :
    2 * rot n * (((s ^ n : ℝ) : ℂ) * oneZv n s) - 2 * rot n ^ 3 * ((qn n s : ℂ) * oneZ n s) =
    ∑ k, (![-4 * rotI n * (Kgv n : ℂ), -4 * rot n ^ 3 * (Kg n : ℂ), -4 * rot n ^ 5] : Fin 3 → ℂ) k *
      ((![fun t => ex t * (t ^ n * av n t), fun t => ex t * pav n t, pabv n] : Fin 3 → ℝ → ℝ) k s : ℂ)
    := by
  rw [oneZv_real h0 h1 hs, oneZ_real h0 h1 hs, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val]
  rw [rotI_inv]
  have r := rot_ne (n := n)
  unfold pav pabv
  push_cast
  field_simp
  ring

theorem one_split_po (h0 : 0 < n) (h1 : n < 1) : ∀ k, Po ((![fun t => ex t * (t ^ n * av n t),
    fun t => ex t * pav n t, pabv n] : Fin 3 → ℝ → ℝ) k) := by
  intro k
  fin_cases k
  · exact Po.expo.mul ((p_po h0 h1).mul (av_po h0 h1))
  · exact Po.expo.mul (pav_po h0 h1)
  · exact pabv_po h0 h1

theorem Tl_exa (h0 : 0 < n) (h1 : n < 1) (t : ℝ) :
    Tl (fun t => ex t * (t ^ n * av n t)) t = 1 / 2 * (ex t * av n t ^ 2) := by
  have p := p_po h0 h1
  have a := av_po h0 h1
  have x := Po.expo
  refine Tl_of (f := fun t => 1 / 2 * (ex t * av n t ^ 2)) (by po) (by po) (fun t => ?_) t
  have a' := av_deriv h0 t
  have x' := ex_deriv t
  refine HasDerivAt.congr_deriv (by dr) ?_
  push_cast
  ring

theorem Tl_expa (h0 : 0 < n) (h1 : n < 1) (t : ℝ) :
    Tl (fun t => ex t * pav n t) t = ex t * av n t * avv n t := by
  have p := pav_po h0 h1
  have a := av_po h0 h1
  have a2 := avv_po h0 h1
  have x := Po.expo
  refine Tl_of (f := fun t => ex t * av n t * avv n t) (by po) (by po) (fun t => ?_) t
  have a' := av_deriv h0 t
  have a2' := avv_der h0 h1 t
  have x' := ex_deriv t
  refine HasDerivAt.congr_deriv (by dr) ?_
  unfold pav
  ring

theorem oneWv_real (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) : oneWv n t =
    rotI n * ((-2 * Kgv n * (ex t * av n t ^ 2) : ℝ) : ℂ) +
    rot n ^ 3 * ((-4 * Kg n * (ex t * av n t * avv n t) : ℝ) : ℂ) +
    rot n ^ 5 * ((-4 * leadv n t : ℝ) : ℂ) := by
  have h := var_out h0 h1 (oneZ_poc h0 h1) (oneZv_poc h0 h1) _ _ (one_split_po h0 h1)
    (one_split h0 h1) ht
  have g : oneWv n t = waveOut n (oneZv n) t + letterOut n (oneZ n) t := rfl
  rw [g, h, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val]
  rw [Tl_exa h0 h1, Tl_expa h0 h1, show Tl (pabv n) t = leadv n t from rfl]
  push_cast
  ring

theorem oneSv_real (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) : oneSv n t =
    rotI n ^ 5 * ((-4 * intBv n * ex t : ℝ) : ℂ) +
    rotI n ^ 3 * ((-4 * Kg n ^ 2 * Kgv n * ex t : ℝ) : ℂ) +
    rotI n * ((-4 * Kgv n * (ex t * mid n t) : ℝ) : ℂ) +
    rot n * ((-2 * Kgv n * Kg n ^ 2 * ex t : ℝ) : ℂ) +
    rot n ^ 3 * ((-4 * Kg n * (ex t * midv n t) : ℝ) : ℂ) +
    rot n ^ 5 * ((-4 * laggv n t : ℝ) : ℂ) := by
  have h := var_in h0 h1 (oneZ_poc h0 h1) (oneZv_poc h0 h1) (oneWv n 0) _ _ (one_split_po h0 h1)
    (one_split h0 h1) ht
  have g : oneSv n t = waveIn n (oneWv n 0) (oneZv n) t + letterIn n (oneZ n) t := rfl
  have c : starRingEnd ℂ (rotI n) = rot n := by rw [rotI_eq, Complex.conj_conj]
  rw [g, h, oneWv_real h0 h1 le_rfl, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val, map_add, map_mul, map_pow, Complex.conj_ofReal, c, ← rotI_eq]
  rw [Lg_ex, Lg_ex, show Lg (pabv n) t = laggv n t from rfl,
    show ∫ y in (0 : ℝ)..t, y ^ n * av n y = mid n t from rfl,
    show ∫ y in (0 : ℝ)..t, pav n y = midv n t from rfl]
  simp only [ex_zero, av_zero, avv_zero, leadv_zero]
  push_cast
  ring

/-! ### Order 5 -/

/-- The six coefficients of the letters of order 5. -/
theorem two_split (h0 : 0 < n) (h1 : n < 1) (s : ℝ) (hs : 0 ≤ s) :
    2 * rot n * (((s ^ n : ℝ) : ℂ) * twoZv n s) - 2 * rot n ^ 3 * ((qn n s : ℂ) * twoZ n s) =
    ∑ k, (![rotI n ^ 3 * ((8 * intBv n : ℝ) : ℂ), rotI n * ((8 * Kg n ^ 2 * Kgv n : ℝ) : ℂ),
      rot n, rot n ^ 3, rot n ^ 5 * (-(Kg n : ℂ)), -rot n ^ 7] : Fin 6 → ℂ) k *
      ((![fun t => ex t * (t ^ n * av n t), fun t => ex t * (t ^ n * av n t),
        fun t => 8 * intB n * (ex t * pav n t) - Kgv n * cTwo n t,
        fun t => 4 * Kg n ^ 3 * (ex t * pav n t) +
          4 * Kg n ^ 2 * Kgv n * (ex t * (t ^ n * av n t)), cTwov n, cThreev n] :
        Fin 6 → ℝ → ℝ) k s : ℂ) := by
  have g : twoZv n s = (zeroWv n s * oneS n s + zeroW n s * oneSv n s + oneWv n s * zeroS n s +
    oneW n s * zeroSv n s) / 2 + oneZ n s * oneZv n s := rfl
  have g2 : twoZ n s = (zeroW n s * oneS n s + oneW n s * zeroS n s + oneZ n s ^ 2) / 2 := rfl
  rw [g, g2, zeroWv_real h0 h1 hs, zeroSv_real h0 h1 hs, oneZv_real h0 h1 hs, oneWv_real h0 h1 hs,
    oneSv_real h0 h1 hs, oneS_real h0 h1 hs, oneW_real h0 h1 hs, oneZ_real h0 h1 hs, zeroW_eq,
    zeroS_eq, ← av_eq h0 h1 hs, show Cg n s = ex s * Kg n from rfl, intC_eq h0 h1,
    Fin.sum_univ_six]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val]
  rw [rotI_inv]
  have r := rot_ne (n := n)
  unfold pav cTwo cTwov cThreev
  push_cast
  field_simp
  ring

theorem two_split_po (h0 : 0 < n) (h1 : n < 1) : ∀ k, Po ((![fun t => ex t * (t ^ n * av n t),
    fun t => ex t * (t ^ n * av n t), fun t => 8 * intB n * (ex t * pav n t) - Kgv n * cTwo n t,
    fun t => 4 * Kg n ^ 3 * (ex t * pav n t) + 4 * Kg n ^ 2 * Kgv n * (ex t * (t ^ n * av n t)),
    cTwov n, cThreev n] : Fin 6 → ℝ → ℝ) k) := by
  have q1 : Po fun t => ex t * (t ^ n * av n t) := Po.expo.mul ((p_po h0 h1).mul (av_po h0 h1))
  have q2 : Po fun t => ex t * pav n t := Po.expo.mul (pav_po h0 h1)
  intro k
  fin_cases k
  · exact q1
  · exact q1
  · exact (q2.smul _).sub ((cTwo_po h0 h1).smul _)
  · exact (q2.smul _).add (q1.smul _)
  · exact cTwov_po h0 h1
  · exact cThreev_po h0 h1

theorem Tl_mix (h0 : 0 < n) (h1 : n < 1) (t : ℝ) :
    Tl (fun t => 8 * intB n * (ex t * pav n t) - Kgv n * cTwo n t) t =
      8 * intB n * (ex t * av n t * avv n t) + Kgv n * xx n t := by
  have p := p_po h0 h1
  have q := pav_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have a2 := avv_po h0 h1
  have m := mid_po h0 h1
  have l := lead_po h0 h1
  have c := cTwo_po h0 h1
  have x := Po.expo
  refine Tl_of (f := fun t => 8 * intB n * (ex t * av n t * avv n t) + Kgv n * xx n t)
    (by unfold xx; po) (by po) (fun t => ?_) t
  have a' := av_deriv h0 t
  have b' := b_deriv h0 t
  have a2' := avv_der h0 h1 t
  have m' := mid_deriv h0 h1 t
  have l' := lead_der h0 h1 t
  have x' := ex_deriv t
  unfold xx
  refine HasDerivAt.congr_deriv (by dr) ?_
  unfold pav cTwo pab
  push_cast
  ring

theorem Tl_low (h0 : 0 < n) (h1 : n < 1) (t : ℝ) :
    Tl (fun t => 4 * Kg n ^ 3 * (ex t * pav n t) +
      4 * Kg n ^ 2 * Kgv n * (ex t * (t ^ n * av n t))) t =
      4 * Kg n ^ 3 * (ex t * av n t * avv n t) + 2 * Kg n ^ 2 * Kgv n * (ex t * av n t ^ 2) := by
  have p := p_po h0 h1
  have q := pav_po h0 h1
  have a := av_po h0 h1
  have a2 := avv_po h0 h1
  have x := Po.expo
  refine Tl_of (f := fun t => 4 * Kg n ^ 3 * (ex t * av n t * avv n t) +
    2 * Kg n ^ 2 * Kgv n * (ex t * av n t ^ 2)) (by po) (by po) (fun t => ?_) t
  have a' := av_deriv h0 t
  have a2' := avv_der h0 h1 t
  have x' := ex_deriv t
  refine HasDerivAt.congr_deriv (by dr) ?_
  unfold pav
  push_cast
  ring

theorem xxv_po (h0 : 0 < n) (h1 : n < 1) : Po (xxv n) := by
  have a := av_po h0 h1
  have b := b_po h0 h1
  have a2 := avv_po h0 h1
  have b2 := Bgv_po h0 h1
  have m := mid_po h0 h1
  have m2 := midv_po h0 h1
  have l := lead_po h0 h1
  have l2 := leadv_po h0 h1
  have x := Po.expo
  unfold xxv
  po

theorem Tl_cTwov (h0 : 0 < n) (h1 : n < 1) (t : ℝ) : Tl (cTwov n) t = -1 * xxv n t := by
  refine Tl_of (f := fun t => -1 * xxv n t) ((xxv_po h0 h1).smul _) (cTwov_po h0 h1)
    (fun t => ?_) t
  have a' := av_deriv h0 t
  have b' := b_deriv h0 t
  have a2' := avv_der h0 h1 t
  have b2' := Bgv_der h0 h1 t
  have m' := mid_deriv h0 h1 t
  have m2' := midv_der h0 h1 t
  have l' := lead_der h0 h1 t
  have l2' := leadv_der h0 h1 t
  have x' := ex_deriv t
  unfold xxv
  refine HasDerivAt.congr_deriv (by dr) ?_
  unfold pav cTwov pabv pab
  push_cast
  ring

theorem twoZ_poc (h0 : 0 < n) (h1 : n < 1) : PoC (twoZ n) := by
  have a := av_po h0 h1
  have b := b_po h0 h1
  have m := mid_po h0 h1
  have l := lead_po h0 h1
  have g := lagg_po h0 h1
  have x := Po.expo
  have w0 : PoC (zeroW n) := PoC.congr ((PoC.const (-2 * rot n)).mul (PoC.real a))
    fun s hs => by rw [zeroW_eq, av_eq h0 h1 hs]
  have s0 : PoC (zeroS n) := PoC.congr (((PoC.const (-2 * rotI n)).mul
    (PoC.real (f := fun s => ex s * Kg n) (by po))).add ((PoC.const (-2 * rot n)).mul (PoC.real b)))
    fun s hs => by rw [zeroS_eq, show Cg n s = ex s * Kg n from rfl]; ring
  have w1 : PoC (oneW n) := PoC.congr ((PoC.const (2 * rot n)).mul
    ((PoC.real (f := fun t => Kg n * (ex t * (av n t * av n t))) (by po)).add
      ((PoC.const (rot n ^ 2)).mul (PoC.real (f := fun t => 2 * lead n t) (by po)))))
    fun s hs => oneW_real h0 h1 hs
  have s1 : PoC (oneS n) := PoC.congr (((PoC.real x).mul ((PoC.const (4 * rotI n ^ 3 * (intB n : ℂ) +
    4 * rotI n * (intC n : ℂ))).add ((PoC.const (4 * rot n)).mul
      (PoC.real (f := fun t => Kg n * mid n t) (by po))))).add
      ((PoC.const (4 * rot n ^ 3)).mul (PoC.real g))) fun s hs => oneS_real h0 h1 hs
  have z1 := oneZ_poc h0 h1
  refine PoC.congr ((((w0.mul s1).add (w1.mul s0)).add (z1.mul z1)).mul (PoC.const (1 / 2)))
    fun s hs => ?_
  show (zeroW n s * oneS n s + oneW n s * zeroS n s + oneZ n s ^ 2) / 2 = _
  ring

theorem twoZv_poc (h0 : 0 < n) (h1 : n < 1) : PoC (twoZv n) := by
  have a := av_po h0 h1
  have b := b_po h0 h1
  have a2 := avv_po h0 h1
  have b2 := Bgv_po h0 h1
  have m := mid_po h0 h1
  have m2 := midv_po h0 h1
  have l := lead_po h0 h1
  have l2 := leadv_po h0 h1
  have g := lagg_po h0 h1
  have g2 := laggv_po h0 h1
  have x := Po.expo
  have w0 : PoC (zeroW n) := PoC.congr ((PoC.const (-2 * rot n)).mul (PoC.real a))
    fun s hs => by rw [zeroW_eq, av_eq h0 h1 hs]
  have s0 : PoC (zeroS n) := PoC.congr (((PoC.const (-2 * rotI n)).mul
    (PoC.real (f := fun s => ex s * Kg n) (by po))).add ((PoC.const (-2 * rot n)).mul (PoC.real b)))
    fun s hs => by rw [zeroS_eq, show Cg n s = ex s * Kg n from rfl]; ring
  have w1 : PoC (oneW n) := PoC.congr ((PoC.const (2 * rot n)).mul
    ((PoC.real (f := fun t => Kg n * (ex t * (av n t * av n t))) (by po)).add
      ((PoC.const (rot n ^ 2)).mul (PoC.real (f := fun t => 2 * lead n t) (by po)))))
    fun s hs => oneW_real h0 h1 hs
  have s1 : PoC (oneS n) := PoC.congr (((PoC.real x).mul ((PoC.const (4 * rotI n ^ 3 * (intB n : ℂ) +
    4 * rotI n * (intC n : ℂ))).add ((PoC.const (4 * rot n)).mul
      (PoC.real (f := fun t => Kg n * mid n t) (by po))))).add
      ((PoC.const (4 * rot n ^ 3)).mul (PoC.real g))) fun s hs => oneS_real h0 h1 hs
  have w0' : PoC (zeroWv n) := PoC.congr ((PoC.const (2 * rot n ^ 3)).mul (PoC.real a2))
    fun s hs => zeroWv_real h0 h1 hs
  have s0' : PoC (zeroSv n) := PoC.congr (((PoC.const (2 * rotI n ^ 3)).mul
    (PoC.real (f := fun s => Kgv n * ex s) (by po))).add
      ((PoC.const (2 * rot n ^ 3)).mul (PoC.real b2))) fun s hs => zeroSv_real h0 h1 hs
  have w1' : PoC (oneWv n) := PoC.congr ((((PoC.const (rotI n)).mul
    (PoC.real (f := fun t => -2 * Kgv n * (ex t * av n t ^ 2)) (by po))).add
    ((PoC.const (rot n ^ 3)).mul
      (PoC.real (f := fun t => -4 * Kg n * (ex t * av n t * avv n t)) (by po)))).add
    ((PoC.const (rot n ^ 5)).mul (PoC.real (f := fun t => -4 * leadv n t) (by po))))
    fun s hs => oneWv_real h0 h1 hs
  have s1' : PoC (oneSv n) := PoC.congr ((((((((PoC.const (rotI n ^ 5)).mul
    (PoC.real (f := fun t => -4 * intBv n * ex t) (by po))).add
    ((PoC.const (rotI n ^ 3)).mul
      (PoC.real (f := fun t => -4 * Kg n ^ 2 * Kgv n * ex t) (by po)))).add
    ((PoC.const (rotI n)).mul
      (PoC.real (f := fun t => -4 * Kgv n * (ex t * mid n t)) (by po)))).add
    ((PoC.const (rot n)).mul
      (PoC.real (f := fun t => -2 * Kgv n * Kg n ^ 2 * ex t) (by po)))).add
    ((PoC.const (rot n ^ 3)).mul
      (PoC.real (f := fun t => -4 * Kg n * (ex t * midv n t)) (by po)))).add
    ((PoC.const (rot n ^ 5)).mul (PoC.real (f := fun t => -4 * laggv n t) (by po)))))
    fun s hs => oneSv_real h0 h1 hs
  refine PoC.congr (((((w0'.mul s1).add (w0.mul s1')).add ((w1'.mul s0).add (w1.mul s0'))).mul
    (PoC.const (1 / 2))).add ((oneZ_poc h0 h1).mul (oneZv_poc h0 h1))) fun s hs => ?_
  show (zeroWv n s * oneS n s + zeroW n s * oneSv n s + oneWv n s * zeroS n s +
    oneW n s * zeroSv n s) / 2 + oneZ n s * oneZv n s = _
  ring

theorem twoWv_real (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) : twoWv n t =
    rotI n ^ 3 * ((4 * intBv n * (ex t * av n t ^ 2) : ℝ) : ℂ) +
    rotI n * ((4 * Kg n ^ 2 * Kgv n * (ex t * av n t ^ 2) : ℝ) : ℂ) +
    rot n * ((8 * intB n * (ex t * av n t * avv n t) + Kgv n * xx n t : ℝ) : ℂ) +
    rot n ^ 3 * ((4 * Kg n ^ 3 * (ex t * av n t * avv n t) +
      2 * Kg n ^ 2 * Kgv n * (ex t * av n t ^ 2) : ℝ) : ℂ) +
    rot n ^ 5 * ((Kg n * xxv n t : ℝ) : ℂ) + rot n ^ 7 * ((-tlv n t : ℝ) : ℂ) := by
  have h := var_out h0 h1 (twoZ_poc h0 h1) (twoZv_poc h0 h1) _ _ (two_split_po h0 h1)
    (two_split h0 h1) ht
  have g : twoWv n t = waveOut n (twoZv n) t + letterOut n (twoZ n) t := rfl
  rw [g, h, Fin.sum_univ_six]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val]
  rw [Tl_exa h0 h1, Tl_mix h0 h1, Tl_low h0 h1, Tl_cTwov h0 h1,
    show Tl (cThreev n) t = tlv n t from rfl]
  push_cast
  ring

theorem phase_alg_seven (i r a b c d e f : ℂ) (h : r * i = 1) :
    i ^ 7 * (i ^ 3 * a + i * b + r * c + r ^ 3 * d + r ^ 5 * e + r ^ 7 * f) =
      i ^ 10 * a + i ^ 8 * b + i ^ 6 * c + i ^ 4 * d + i ^ 2 * e + f := by
  have h3 : r ^ 3 * i ^ 3 = 1 := by rw [← mul_pow, h, one_pow]
  have h5 : r ^ 5 * i ^ 5 = 1 := by rw [← mul_pow, h, one_pow]
  have h7 : r ^ 7 * i ^ 7 = 1 := by rw [← mul_pow, h, one_pow]
  linear_combination i ^ 6 * c * h + i ^ 4 * d * h3 + i ^ 2 * e * h5 + f * h7

/-- **The integrand of D₅ in real numbers**, for all n between 0 and 1. -/
theorem d_five_phases (h0 : 0 < n) (h1 : n < 1) (ht : 0 ≤ t) : dFiveDensity n t =
    Real.cos (5 * (Real.pi * n)) * (4 * intBv n * (ex t * av n t ^ 2)) +
    Real.cos (4 * (Real.pi * n)) * (4 * Kg n ^ 2 * Kgv n * (ex t * av n t ^ 2)) +
    Real.cos (3 * (Real.pi * n)) * (8 * intB n * (ex t * av n t * avv n t) + Kgv n * xx n t) +
    Real.cos (2 * (Real.pi * n)) * (4 * Kg n ^ 3 * (ex t * av n t * avv n t) +
      2 * Kg n ^ 2 * Kgv n * (ex t * av n t ^ 2)) +
    Real.cos (Real.pi * n) * (Kg n * xxv n t) + -tlv n t := by
  have a10 : ((10 : ℕ) : ℝ) * (Real.pi * n / 2) = 5 * (Real.pi * n) := by push_cast; ring
  have a8 : ((8 : ℕ) : ℝ) * (Real.pi * n / 2) = 4 * (Real.pi * n) := by push_cast; ring
  have a6 : ((6 : ℕ) : ℝ) * (Real.pi * n / 2) = 3 * (Real.pi * n) := by push_cast; ring
  have a4 : ((4 : ℕ) : ℝ) * (Real.pi * n / 2) = 2 * (Real.pi * n) := by push_cast; ring
  have a2 : ((2 : ℕ) : ℝ) * (Real.pi * n / 2) = Real.pi * n := by push_cast; ring
  unfold dFiveDensity
  rw [twoWv_real h0 h1 ht, phase_alg_seven _ _ _ _ _ _ _ _ (rot_mul_rotI n)]
  simp only [Complex.add_re, phase_re, Complex.ofReal_re, a10, a8, a6, a4, a2]

end FHTZeros
