import FHTZeros.Definitions

/-!
# The finite part as a number

`Audible P f` speaks about lists of dilation steps. Here the finite part of ∫₀^∞ r^(2−P) f(r) dr
becomes a number: `Fp P f v` says that it exists and equals v. It is unique (`Fp.unique`), linear
(`Fp.add`, `Fp.smul`), equal to the integral where that converges (`fp_good`), and a power cut off
at T has the finite part T^q/q with q = e + 3 − P (`fp_cut`). For such f, `Audible P f` means
exactly v ≠ 0 (`audible_iff`).
-/

namespace FHTZeros
open Set MeasureTheory FHTNum
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

def Good (P : ℝ) (f : ℝ → ℝ) : Prop :=
  IntegrableOn (fun r : ℝ => r ^ 2 * (r ^ (-P) * f r)) (Ioi 0)

noncomputable def val (P : ℝ) (f : ℝ → ℝ) : ℝ := ∫ r in Ioi (0 : ℝ), r ^ 2 * (r ^ (-P) * f r)

/-- One step multiplies the finite part by this number. -/
noncomputable def st (P g : ℝ) : ℝ := 8 * (2 : ℝ) ^ (-P) - (1 / 2 : ℝ) ^ g

noncomputable def pro (P : ℝ) : List ℝ → ℝ
  | [] => 1
  | g :: L => st P g * pro P L

variable {P : ℝ} {f g : ℝ → ℝ} {v w : ℝ}

theorem st_ne {e : ℝ} (h : e ≠ P - 3) : st P e ≠ 0 := by
  have a : (1 / 2 : ℝ) ^ e = (2 : ℝ) ^ (-e) := by
    rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
  have b : (8 : ℝ) * (2 : ℝ) ^ (-P) = (2 : ℝ) ^ (3 - P) := by
    have c : (2 : ℝ) ^ (3 : ℝ) = 8 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [sub_eq_add_neg, Real.rpow_add two_pos, c]
  intro z
  unfold st at z
  rw [a, b, sub_eq_zero] at z
  have l := congrArg Real.log z
  rw [Real.log_rpow two_pos, Real.log_rpow two_pos] at l
  have k := mul_right_cancel₀ (Real.log_pos one_lt_two).ne' l
  apply h
  linarith

theorem pro_ne : ∀ L : List ℝ, (∀ e ∈ L, e ≠ P - 3) → pro P L ≠ 0
  | [], _ => one_ne_zero
  | e :: L, h => mul_ne_zero (st_ne (h e List.mem_cons_self))
      (pro_ne L fun x hx => h x (List.mem_cons_of_mem e hx))

theorem pro_append : ∀ L M : List ℝ, pro P (L ++ M) = pro P L * pro P M
  | [], M => (one_mul (pro P M)).symm
  | e :: L, M => by
      show st P e * pro P (L ++ M) = st P e * pro P L * pro P M
      rw [pro_append L M, mul_assoc]

/-! ### Integrable functions -/

theorem good_congr (h : ∀ r, 0 < r → f r = g r) (hf : Good P f) : Good P g := by
  have hf' : IntegrableOn (fun r : ℝ => r ^ 2 * (r ^ (-P) * f r)) (Ioi 0) := hf
  refine hf'.congr_fun (fun r hr => ?_) measurableSet_Ioi
  show r ^ 2 * (r ^ (-P) * f r) = r ^ 2 * (r ^ (-P) * g r)
  rw [h r (mem_Ioi.mp hr)]

theorem val_congr (h : ∀ r, 0 < r → f r = g r) : val P f = val P g := by
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  show r ^ 2 * (r ^ (-P) * f r) = r ^ 2 * (r ^ (-P) * g r)
  rw [h r (mem_Ioi.mp hr)]

theorem good_add (hf : Good P f) (hg : Good P g) :
    Good P (fun r => f r + g r) ∧ val P (fun r => f r + g r) = val P f + val P g := by
  have hf' : IntegrableOn (fun r : ℝ => r ^ 2 * (r ^ (-P) * f r)) (Ioi 0) := hf
  have hg' : IntegrableOn (fun r : ℝ => r ^ 2 * (r ^ (-P) * g r)) (Ioi 0) := hg
  have i : IntegrableOn (fun r : ℝ => r ^ 2 * (r ^ (-P) * f r) + r ^ 2 * (r ^ (-P) * g r))
    (Ioi 0) := Integrable.add hf' hg'
  have s := integral_add hf' hg'
  have e : ∀ r : ℝ, r ^ 2 * (r ^ (-P) * f r) + r ^ 2 * (r ^ (-P) * g r) =
      r ^ 2 * (r ^ (-P) * (f r + g r)) := fun r => by ring
  refine ⟨i.congr_fun (fun r _ => e r) measurableSet_Ioi, ?_⟩
  unfold val
  rw [← s]
  exact setIntegral_congr_fun measurableSet_Ioi fun r _ => (e r).symm

theorem good_smul (c : ℝ) (hf : Good P f) :
    Good P (fun r => c * f r) ∧ val P (fun r => c * f r) = c * val P f := by
  have hf' : IntegrableOn (fun r : ℝ => r ^ 2 * (r ^ (-P) * f r)) (Ioi 0) := hf
  have i : IntegrableOn (fun r : ℝ => c * (r ^ 2 * (r ^ (-P) * f r))) (Ioi 0) :=
    Integrable.const_mul hf' c
  have e : ∀ r : ℝ, c * (r ^ 2 * (r ^ (-P) * f r)) = r ^ 2 * (r ^ (-P) * (c * f r)) :=
    fun r => by ring
  refine ⟨i.congr_fun (fun r _ => e r) measurableSet_Ioi, ?_⟩
  unfold val
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun r _ => (e r).symm

theorem good_half (hf : Good P f) : Good P (fun r => f (r / 2)) ∧
    val P (fun r => f (r / 2)) = 8 * (2 : ℝ) ^ (-P) * val P f := by
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun r : ℝ => r ^ 2 * (r ^ (-P) * f r) := ⟨_, rfl⟩
  have hf' : IntegrableOn h (Ioi 0) := by
    rw [hh]
    exact hf
  have p : (0 : ℝ) < 1 / 2 := by norm_num
  have i : IntegrableOn (fun r => h (1 / 2 * r)) (Ioi 0) := by
    refine (integrableOn_Ioi_comp_mul_left_iff h 0 p).2 ?_
    rw [mul_zero]
    exact hf'
  have s := integral_comp_mul_left_Ioi h 0 p
  rw [mul_zero, smul_eq_mul] at s
  have e : ∀ r : ℝ, r ∈ Ioi (0 : ℝ) →
      4 * (2 : ℝ) ^ (-P) * h (1 / 2 * r) = r ^ 2 * (r ^ (-P) * f (r / 2)) := by
    intro r hr
    have r0 : 0 ≤ 1 / 2 * r := mul_nonneg p.le (mem_Ioi.mp hr).le
    have k : r ^ (-P) = (2 : ℝ) ^ (-P) * (1 / 2 * r) ^ (-P) := by
      rw [← Real.mul_rpow zero_le_two r0]
      congr 1
      ring
    have a : f (1 / 2 * r) = f (r / 2) := by
      congr 1
      ring
    rw [hh]
    show 4 * (2 : ℝ) ^ (-P) * ((1 / 2 * r) ^ 2 * ((1 / 2 * r) ^ (-P) * f (1 / 2 * r))) = _
    rw [k, a]
    ring
  have i' : IntegrableOn (fun r => 4 * (2 : ℝ) ^ (-P) * h (1 / 2 * r)) (Ioi 0) :=
    Integrable.const_mul i _
  refine ⟨i'.congr_fun e measurableSet_Ioi, ?_⟩
  have t : val P (fun r => f (r / 2)) = ∫ r in Ioi (0 : ℝ), 4 * (2 : ℝ) ^ (-P) * h (1 / 2 * r) :=
    (setIntegral_congr_fun measurableSet_Ioi e).symm
  have u : val P f = ∫ r in Ioi (0 : ℝ), h r := by
    rw [hh]
    rfl
  rw [t, integral_const_mul, s, u]
  ring

theorem good_dil (e : ℝ) (hf : Good P f) :
    Good P (dil e f) ∧ val P (dil e f) = st P e * val P f := by
  obtain ⟨a1, a2⟩ := good_half hf
  obtain ⟨b1, b2⟩ := good_smul (-(1 / 2 : ℝ) ^ e) hf
  obtain ⟨c1, c2⟩ := good_add a1 b1
  have k : ∀ r : ℝ, 0 < r → f (r / 2) + -(1 / 2 : ℝ) ^ e * f r = dil e f r := fun r _ => by
    show _ = f (r / 2) - (1 / 2 : ℝ) ^ e * f r
    ring
  refine ⟨good_congr k c1, ?_⟩
  rw [← val_congr k, c2, a2, b2]
  unfold st
  ring

/-! ### Lists of steps -/

theorem dil_comm (a b : ℝ) (f : ℝ → ℝ) : dil a (dil b f) = dil b (dil a f) := by
  funext t
  show f (t / 2 / 2) - (1 / 2 : ℝ) ^ b * f (t / 2) -
      (1 / 2 : ℝ) ^ a * (f (t / 2) - (1 / 2 : ℝ) ^ b * f t) =
    f (t / 2 / 2) - (1 / 2 : ℝ) ^ a * f (t / 2) -
      (1 / 2 : ℝ) ^ b * (f (t / 2) - (1 / 2 : ℝ) ^ a * f t)
  ring

theorem Dl_dil : ∀ (L : List ℝ) (a : ℝ) (f : ℝ → ℝ), Dl L (dil a f) = dil a (Dl L f)
  | [], _, _ => rfl
  | b :: L, a, f => by
      show Dl L (dil b (dil a f)) = dil a (Dl L (dil b f))
      rw [dil_comm b a f]
      exact Dl_dil L a (dil b f)

theorem Dl_append : ∀ (L M : List ℝ) (f : ℝ → ℝ), Dl (L ++ M) f = Dl M (Dl L f)
  | [], _, _ => rfl
  | a :: L, M, f => Dl_append L M (dil a f)

theorem Dl_comm : ∀ (M L : List ℝ) (f : ℝ → ℝ), Dl M (Dl L f) = Dl L (Dl M f)
  | [], _, _ => rfl
  | a :: M, L, f => by
      show Dl M (dil a (Dl L f)) = Dl L (Dl M (dil a f))
      rw [← Dl_dil L a f]
      exact Dl_comm M L (dil a f)

theorem Dl_add : ∀ (L : List ℝ) (f g : ℝ → ℝ),
    Dl L (fun t => f t + g t) = fun t => Dl L f t + Dl L g t
  | [], _, _ => rfl
  | a :: L, f, g => by
      have e : dil a (fun t => f t + g t) = fun t => dil a f t + dil a g t := by
        funext t
        show f (t / 2) + g (t / 2) - (1 / 2 : ℝ) ^ a * (f t + g t) =
          f (t / 2) - (1 / 2 : ℝ) ^ a * f t + (g (t / 2) - (1 / 2 : ℝ) ^ a * g t)
        ring
      show Dl L (dil a fun t => f t + g t) = _
      rw [e]
      exact Dl_add L (dil a f) (dil a g)

theorem Dl_smul : ∀ (L : List ℝ) (c : ℝ) (f : ℝ → ℝ),
    Dl L (fun t => c * f t) = fun t => c * Dl L f t
  | [], _, _ => rfl
  | a :: L, c, f => by
      have e : dil a (fun t => c * f t) = fun t => c * dil a f t := by
        funext t
        show c * f (t / 2) - (1 / 2 : ℝ) ^ a * (c * f t) =
          c * (f (t / 2) - (1 / 2 : ℝ) ^ a * f t)
        ring
      show Dl L (dil a fun t => c * f t) = _
      rw [e]
      exact Dl_smul L c (dil a f)

theorem Dl_congr : ∀ (L : List ℝ) (f g : ℝ → ℝ), (∀ r, 0 < r → f r = g r) →
    ∀ r, 0 < r → Dl L f r = Dl L g r
  | [], _, _, h => h
  | a :: L, f, g, h => Dl_congr L (dil a f) (dil a g) fun r hr => by
      show f (r / 2) - (1 / 2 : ℝ) ^ a * f r = g (r / 2) - (1 / 2 : ℝ) ^ a * g r
      rw [h r hr, h (r / 2) (half_pos hr)]

theorem good_Dl : ∀ (L : List ℝ) (f : ℝ → ℝ), Good P f →
    Good P (Dl L f) ∧ val P (Dl L f) = pro P L * val P f
  | [], f, h => ⟨h, (one_mul (val P f)).symm⟩
  | a :: L, f, h => by
      obtain ⟨h1, h2⟩ := good_dil a h
      obtain ⟨k1, k2⟩ := good_Dl L (dil a f) h1
      refine ⟨k1, ?_⟩
      show val P (Dl L (dil a f)) = st P a * pro P L * val P f
      rw [k2, h2]
      ring

/-! ### The finite part -/

/-- The finite part of ∫₀^∞ r^(2−P) f(r) dr exists and is v. -/
def Fp (P : ℝ) (f : ℝ → ℝ) (v : ℝ) : Prop := ∃ L : List ℝ, (∀ e ∈ L, e ≠ P - 3) ∧
  Good P (Dl L f) ∧ val P (Dl L f) = pro P L * v

theorem fp_good (hf : Good P f) : Fp P f (val P f) :=
  ⟨[], fun e he => absurd he List.not_mem_nil, hf, (one_mul (val P f)).symm⟩

theorem Fp.congr (hf : Fp P f v) (h : ∀ r, 0 < r → f r = g r) : Fp P g v := by
  obtain ⟨L, hL, a, b⟩ := hf
  have k := Dl_congr L f g h
  exact ⟨L, hL, good_congr k a, (val_congr k).symm.trans b⟩

theorem Fp.more {L : List ℝ} (a : Good P (Dl L f)) (b : val P (Dl L f) = pro P L * v)
    (M : List ℝ) : Good P (Dl (L ++ M) f) ∧ val P (Dl (L ++ M) f) = pro P (L ++ M) * v := by
  obtain ⟨c, d⟩ := good_Dl M (Dl L f) a
  rw [Dl_append]
  refine ⟨c, ?_⟩
  rw [d, b, pro_append]
  ring

theorem Fp.more' {L : List ℝ} (a : Good P (Dl L f)) (b : val P (Dl L f) = pro P L * v)
    (M : List ℝ) : Good P (Dl (M ++ L) f) ∧ val P (Dl (M ++ L) f) = pro P (M ++ L) * v := by
  obtain ⟨c, d⟩ := Fp.more a b M
  have e : Dl (M ++ L) f = Dl (L ++ M) f := by
    rw [Dl_append, Dl_append, Dl_comm]
  have k : pro P (M ++ L) = pro P (L ++ M) := by
    rw [pro_append, pro_append, mul_comm]
  rw [e, k]
  exact ⟨c, d⟩

theorem mem_two {L M : List ℝ} {c : ℝ} (hL : ∀ e ∈ L, e ≠ c) (hM : ∀ e ∈ M, e ≠ c) :
    ∀ e ∈ L ++ M, e ≠ c := fun e he => (List.mem_append.1 he).elim (hL e) (hM e)

theorem Fp.add (hf : Fp P f v) (hg : Fp P g w) : Fp P (fun t => f t + g t) (v + w) := by
  obtain ⟨L, hL, a, b⟩ := hf
  obtain ⟨M, hM, c, d⟩ := hg
  obtain ⟨a1, b1⟩ := Fp.more a b M
  obtain ⟨c1, d1⟩ := Fp.more' c d L
  obtain ⟨s, t⟩ := good_add a1 c1
  refine ⟨L ++ M, mem_two hL hM, ?_, ?_⟩
  · rw [Dl_add]
    exact s
  · rw [Dl_add, t, b1, d1]
    ring

theorem Fp.smul (c : ℝ) (hf : Fp P f v) : Fp P (fun t => c * f t) (c * v) := by
  obtain ⟨L, hL, a, b⟩ := hf
  obtain ⟨s, t⟩ := good_smul c a
  refine ⟨L, hL, ?_, ?_⟩
  · rw [Dl_smul]
    exact s
  · rw [Dl_smul, t, b]
    ring

theorem Fp.unique (h : Fp P f v) (k : Fp P f w) : v = w := by
  obtain ⟨L, hL, a, b⟩ := h
  obtain ⟨M, hM, c, d⟩ := k
  have b1 := (Fp.more a b M).2
  have d1 := (Fp.more' c d L).2
  exact mul_left_cancel₀ (pro_ne _ (mem_two hL hM)) (b1.symm.trans d1)

/-- **`Audible` says that the finite part is not zero.** -/
theorem audible_iff (h : Fp P f v) : Audible P f ↔ v ≠ 0 := by
  obtain ⟨L, hL, a, b⟩ := h
  constructor
  · rintro ⟨M, c, d⟩ z
    have c' : Good P (Dl M f) := c
    have d' : val P (Dl M f) ≠ 0 := d
    have q := (good_Dl L (Dl M f) c').2
    have p := (Fp.more a b M).2
    rw [Dl_append, Dl_comm M L f, q, z, mul_zero] at p
    exact mul_ne_zero (pro_ne L hL) d' p
  · intro z
    refine ⟨L, a, ?_⟩
    have d : val P (Dl L f) ≠ 0 := by
      rw [b]
      exact mul_ne_zero (pro_ne L hL) z
    exact d

/-! ### Powers -/

/-- The power r^e up to T, and 0 beyond. -/
noncomputable def cut (T e t : ℝ) : ℝ := if t ≤ T then t ^ e else 0

theorem dil_cut {T e r : ℝ} (hT : 0 < T) (hr : 0 < r) : r ^ 2 * (r ^ (-P) * dil e (cut T e) r) =
    (Ioc T (2 * T)).indicator (fun r : ℝ => (1 / 2 : ℝ) ^ e * r ^ (e + 2 - P)) r := by
  have h : (r / 2) ^ e = (1 / 2 : ℝ) ^ e * r ^ e := by
    rw [← Real.mul_rpow (by norm_num) hr.le]
    congr 1
    ring
  have d : dil e (cut T e) r = (if r / 2 ≤ T then (r / 2) ^ e else 0) -
    (1 / 2 : ℝ) ^ e * (if r ≤ T then r ^ e else 0) := rfl
  rw [d]
  by_cases h1 : r ≤ T
  · have h2 : r / 2 ≤ T := by linarith
    have h3 : r ∉ Ioc T (2 * T) := fun m => absurd m.1 (not_lt.2 h1)
    rw [ite_eq_left h1, ite_eq_left h2, indicator_of_notMem h3, h, sub_self, mul_zero, mul_zero]
  · by_cases h2 : r / 2 ≤ T
    · have h3 : r ∈ Ioc T (2 * T) := ⟨not_le.1 h1, by linarith⟩
      rw [ite_eq_right h1, ite_eq_left h2, indicator_of_mem h3, h, mul_zero, sub_zero]
      have p : r ^ (e + 2 - P) = r ^ 2 * (r ^ (-P) * r ^ e) := by
        rw [show e + 2 - P = 2 + (-P + e) by ring, Real.rpow_add hr, Real.rpow_add hr,
          Real.rpow_two]
      rw [p]
      ring
    · have h3 : r ∉ Ioc T (2 * T) := fun m => h2 (by linarith [m.2])
      rw [ite_eq_right h1, ite_eq_right h2, indicator_of_notMem h3, mul_zero, sub_zero, mul_zero, mul_zero]

/-- The finite part of a power cut off at T is T^q/q with q = e + 3 − P. -/
theorem fp_cut {T e : ℝ} (hT : 0 < T) (he : e ≠ P - 3) :
    Fp P (cut T e) (T ^ (e + 3 - P) / (e + 3 - P)) := by
  have q0 : e + 3 - P ≠ 0 := fun h => he (by linarith)
  have T2 : T ≤ 2 * T := by linarith
  have z : (0 : ℝ) ∉ uIcc T (2 * T) := by
    rw [uIcc_of_le T2]
    exact fun m => absurd m.1 (not_le.2 hT)
  have i0 : IntervalIntegrable (fun r : ℝ => r ^ (e + 2 - P)) volume T (2 * T) :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr z)
  have i1 : IntegrableOn (fun r : ℝ => r ^ (e + 2 - P)) (Ioc T (2 * T)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T2).1 i0
  have i2 : IntegrableOn (fun r : ℝ => (1 / 2 : ℝ) ^ e * r ^ (e + 2 - P)) (Ioc T (2 * T)) :=
    Integrable.const_mul i1 _
  have i3 := (i2.integrable_indicator measurableSet_Ioc).integrableOn (s := Ioi (0 : ℝ))
  have k : ∀ r ∈ Ioi (0 : ℝ), (Ioc T (2 * T)).indicator
      (fun r : ℝ => (1 / 2 : ℝ) ^ e * r ^ (e + 2 - P)) r =
      r ^ 2 * (r ^ (-P) * dil e (cut T e) r) := fun r hr => (dil_cut hT (mem_Ioi.mp hr)).symm
  refine ⟨[e], fun x hx => ?_, i3.congr_fun k measurableSet_Ioi, ?_⟩
  · rw [List.mem_singleton.1 hx]
    exact he
  · have v1 : val P (Dl [e] (cut T e)) = ∫ r in Ioi (0 : ℝ), (Ioc T (2 * T)).indicator
        (fun r : ℝ => (1 / 2 : ℝ) ^ e * r ^ (e + 2 - P)) r :=
      (setIntegral_congr_fun measurableSet_Ioi k).symm
    have s : Ioi (0 : ℝ) ∩ Ioc T (2 * T) = Ioc T (2 * T) :=
      inter_eq_right.2 fun x hx => mem_Ioi.2 (hT.trans hx.1)
    have r1 : e + 2 - P ≠ -1 := fun h => q0 (by linarith)
    have v2 := integral_rpow (a := T) (b := 2 * T) (r := e + 2 - P) (Or.inr ⟨r1, z⟩)
    rw [show e + 2 - P + 1 = e + 3 - P by ring] at v2
    have m : (2 * T) ^ (e + 3 - P) = (2 : ℝ) ^ (e + 3 - P) * T ^ (e + 3 - P) :=
      Real.mul_rpow zero_le_two hT.le
    have c : (1 / 2 : ℝ) ^ e * (2 : ℝ) ^ (e + 3 - P) = 8 * (2 : ℝ) ^ (-P) := by
      have a : (1 / 2 : ℝ) ^ e = (2 : ℝ) ^ (-e) := by
        rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
      have b : (2 : ℝ) ^ (3 : ℝ) = 8 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      rw [a, ← Real.rpow_add two_pos, show -e + (e + 3 - P) = 3 + -P by ring,
        Real.rpow_add two_pos, b]
    rw [v1, setIntegral_indicator measurableSet_Ioc, s, integral_const_mul,
      ← intervalIntegral.integral_of_le T2, v2, m]
    show _ = (8 * (2 : ℝ) ^ (-P) - (1 / 2 : ℝ) ^ e) * 1 * _
    rw [← c]
    ring

end FHTZeros
