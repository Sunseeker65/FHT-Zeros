import FHTZeros.NearInt

/-!
# The finite part from the series at the bang

`Nm.Is.value`: the finite part of a function that is cut off at s = 1, from its series, and the
program number for it. Words may be left out; then their share is named in the statement.
-/

namespace FHTZeros
open Set MeasureTheory
set_option linter.unusedVariables false

/-! ### Finite parts: sums, scaling, the part far out -/

theorem fp_zero (P : ℝ) : Fp P (fun _ => 0) 0 := by
  have g : Good P fun _ => 0 := by
    show IntegrableOn (fun r : ℝ => r ^ 2 * (r ^ (-P) * 0)) (Ioi 0)
    simp
  have v : val P (fun _ => 0) = 0 := by
    show ∫ r in Ioi (0 : ℝ), r ^ 2 * (r ^ (-P) * 0) = 0
    simp
  have := fp_good g
  rwa [v] at this

theorem fp_sum {ι : Type*} {P : ℝ} (s : Finset ι) (f : ι → ℝ → ℝ) (v : ι → ℝ) (h : ∀ i ∈ s, Fp P (f i) (v i)) :
    Fp P (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fp_zero P
  | insert a s ha ih =>
    have := (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using this

theorem good_scale {P T : ℝ} {f : ℝ → ℝ} (hT : 0 < T) (hf : Good P f) :
    Good P (fun s => f (T * s)) ∧ val P (fun s => f (T * s)) = T ^ (P - 3) * val P f := by
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, h = fun r : ℝ => r ^ 2 * (r ^ (-P) * f r) := ⟨_, rfl⟩
  have hf' : IntegrableOn h (Ioi 0) := by
    rw [hh]
    exact hf
  have e : ∀ r ∈ Ioi (0 : ℝ), T ^ (P - 2) * h (T * r) = r ^ 2 * (r ^ (-P) * f (T * r)) := by
    intro r hr
    have r0 : (0 : ℝ) < r := hr
    rw [hh]
    show T ^ (P - 2) * ((T * r) ^ 2 * ((T * r) ^ (-P) * f (T * r))) = _
    rw [Real.mul_rpow hT.le r0.le, mul_pow]
    have : T ^ (P - 2) * (T ^ 2 * T ^ (-P)) = 1 := by
      rw [← Real.rpow_natCast T 2, ← Real.rpow_add hT, ← Real.rpow_add hT]
      rw [show P - 2 + (((2 : ℕ) : ℝ) + -P) = 0 by push_cast; ring, Real.rpow_zero]
    linear_combination (r ^ 2 * (r ^ (-P) * f (T * r))) * this
  have i : IntegrableOn (fun r => h (T * r)) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff h 0 hT).2 (by rwa [mul_zero])
    exact this
  have j : ∫ r in Ioi (0 : ℝ), h (T * r) = T⁻¹ * ∫ r in Ioi (0 : ℝ), h r := by
    have := integral_comp_mul_left_Ioi h 0 hT
    rwa [mul_zero, smul_eq_mul] at this
  constructor
  · exact IntegrableOn.congr_fun (i.const_mul (T ^ (P - 2))) e measurableSet_Ioi
  · show ∫ r in Ioi (0 : ℝ), r ^ 2 * (r ^ (-P) * f (T * r)) = T ^ (P - 3) * ∫ r in Ioi (0 : ℝ), r ^ 2 * (r ^ (-P) * f r)
    rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, j, ← mul_assoc, hh,
      show P - 3 = P - 2 - 1 by ring, Real.rpow_sub_one hT.ne', div_eq_mul_inv]

theorem Dl_scale (T : ℝ) : ∀ (L : List ℝ) (f : ℝ → ℝ), Dl L (fun s => f (T * s)) = fun s => Dl L f (T * s)
  | [], _ => rfl
  | a :: L, f => by
      show Dl L (dil a fun s => f (T * s)) = fun s => Dl L (dil a f) (T * s)
      rw [← Dl_scale T L (dil a f)]
      congr 1
      funext s
      show f (T * (s / 2)) - _ * f (T * s) = f (T * s / 2) - _ * f (T * s)
      rw [mul_div_assoc]

theorem Fp.scale {P T v : ℝ} {f : ℝ → ℝ} (hT : 0 < T) (h : Fp P f v) :
    Fp P (fun s => f (T * s)) (T ^ (P - 3) * v) := by
  obtain ⟨L, hL, a, b⟩ := h
  obtain ⟨c, d⟩ := good_scale hT a
  refine ⟨L, hL, ?_, ?_⟩
  · rw [Dl_scale]
    exact c
  · rw [Dl_scale, d, b]
    ring

theorem fp_far {P : ℝ} {g : ℝ → ℝ} (h : IntegrableOn (fun s : ℝ => s ^ 2 * (s ^ (-P) * g s)) (Ioi 1)) :
    Fp P (fun s => if s ≤ 1 then 0 else g s) (∫ s in Ioi (1 : ℝ), s ^ 2 * (s ^ (-P) * g s)) := by
  have e : (fun s : ℝ => s ^ 2 * (s ^ (-P) * if s ≤ 1 then 0 else g s)) =
      (Ioi (1 : ℝ)).indicator fun s => s ^ 2 * (s ^ (-P) * g s) := by
    funext s
    by_cases c : s ≤ 1
    · rw [indicator_of_notMem (by simpa using c)]
      simp [c]
    · rw [indicator_of_mem (by simpa using c)]
      simp [c]
  have G : Good P fun s => if s ≤ 1 then 0 else g s := by
    show IntegrableOn (fun s : ℝ => s ^ 2 * (s ^ (-P) * if s ≤ 1 then 0 else g s)) (Ioi 0)
    rw [e]
    exact ((integrable_indicator_iff measurableSet_Ioi).2 h).integrableOn
  have V : val P (fun s => if s ≤ 1 then 0 else g s) = ∫ s in Ioi (1 : ℝ), s ^ 2 * (s ^ (-P) * g s) := by
    show ∫ s in Ioi (0 : ℝ), s ^ 2 * (s ^ (-P) * if s ≤ 1 then 0 else g s) = _
    rw [e, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi]
    norm_num
  have := fp_good G
  rwa [V] at this

/-- A small remainder. -/
theorem fp_rest {P : ℝ} {N : ℕ} {g : ℝ → ℝ} {C : ℝ} (hP : P ≤ N + 2) (hc : Continuous g)
    (hg : ∀ s, 0 ≤ s → s ≤ 1 → |g s| ≤ C * s ^ N) :
    ∃ r, Fp P (fun s => if s ≤ 1 then g s else 0) r ∧ |r| ≤ C := by
  have b : ∀ s ∈ Ioc (0 : ℝ) 1, ‖s ^ 2 * (s ^ (-P) * g s)‖ ≤ C := by
    intro s hs
    have s0 : 0 < s := hs.1
    have q := Real.rpow_pos_of_pos s0 (-P)
    have C0 : 0 ≤ C := by
      have := (abs_nonneg _).trans (hg 1 zero_le_one le_rfl)
      simpa using this
    have e : s ^ 2 * (s ^ (-P) * s ^ N) = s ^ (2 + -P + N) := by
      rw [Real.rpow_add s0, Real.rpow_add s0, Real.rpow_natCast, Real.rpow_ofNat]
      ring
    have l : s ^ (2 + -P + N) ≤ 1 := Real.rpow_le_one s0.le hs.2 (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos q, abs_of_pos (pow_pos s0 2)]
    calc s ^ 2 * (s ^ (-P) * |g s|) ≤ s ^ 2 * (s ^ (-P) * (C * s ^ N)) := by
          have := hg s s0.le hs.2
          gcongr
      _ = C * (s ^ 2 * (s ^ (-P) * s ^ N)) := by ring
      _ ≤ C := by
          rw [e]
          exact mul_le_of_le_one_right C0 l
  have e : (fun s : ℝ => s ^ 2 * (s ^ (-P) * if s ≤ 1 then g s else 0)) =
      (Iic (1 : ℝ)).indicator fun s => s ^ 2 * (s ^ (-P) * g s) := by
    funext s
    by_cases c : s ≤ 1
    · rw [indicator_of_mem (by simpa using c)]
      simp [c]
    · rw [indicator_of_notMem (by simpa using c)]
      simp [c]
  have cI : IntegrableOn (fun _ : ℝ => C) (Ioc 0 1) := by simp
  have I : IntegrableOn (fun s : ℝ => s ^ 2 * (s ^ (-P) * g s)) (Ioc 0 1) := by
    refine Integrable.mono' cI ?_ ((ae_restrict_mem measurableSet_Ioc).mono b)
    refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioc
    exact ((continuousAt_id.pow 2).mul ((Real.continuousAt_rpow_const _ _ (Or.inl hs.1.ne')).mul
      hc.continuousAt)).continuousWithinAt
  have G : Good P fun s => if s ≤ 1 then g s else 0 := by
    show IntegrableOn (fun s : ℝ => s ^ 2 * (s ^ (-P) * if s ≤ 1 then g s else 0)) (Ioi 0)
    rw [e, IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
    exact I
  refine ⟨_, fp_good G, ?_⟩
  show |∫ s in Ioi (0 : ℝ), s ^ 2 * (s ^ (-P) * if s ≤ 1 then g s else 0)| ≤ C
  rw [e, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  have := norm_integral_le_of_norm_le cI ((ae_restrict_mem measurableSet_Ioc).mono b)
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  simp

end FHTZeros

namespace FHTZeros.TM
open Polynomial Set MeasureTheory
set_option linter.unusedVariables false

variable {n v : ℝ} {S : ℕ → ℕ → Prop} {f : ℝ → ℝ} {p : Pl}

/-! ### One word -/

/-- The factor ν at a collision. -/
def pf (pole : Bool) (v : ℝ) : ℝ := if pole then v else 1

theorem wVal_ok (hv : |v| ≤ 1) (hp : p.At n v) (hR : 0 < p.R) (pole : Bool) (jc mp : ℤ) (w : V4)
    (h0 : (jc : ℝ) + mp * n ≠ 0) (hd : 0 < (wVal p pole jc mp w).2.2) :
    |pf pole v * (ev4 v w / (jc + mp * n)) - ev4 v (wVal p pole jc mp w).1| ≤ ((wVal p pole jc mp w).2.1 : ℕ) ∧
      |pf pole v / (jc + mp * n)| ≤ p.R / ((wVal p pole jc mp w).2.2 : ℕ) := by
  have R0 : (0 : ℝ) < p.R := by exact_mod_cast hR
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = jc + mp * n := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℤ, A = jc * p.R + mp * p.N0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = mp * p.W := ⟨_, rfl⟩
  have AB : (A : ℝ) + B * v = p.R * δ := by
    have : (p.R : ℝ) * n = p.N0 + p.W * v := hp
    rw [hA, hB, hδ]
    push_cast
    linear_combination (-(mp : ℝ)) * this
  rw [← hδ] at h0 ⊢
  unfold wVal at hd ⊢
  simp only [← hA, ← hB] at hd ⊢
  by_cases a0 : A = 0
  · simp only [a0, beq_self_eq_true, ite_true] at hd ⊢
    cases pole with
    | false => simp at hd
    | true =>
      simp only [ite_true] at hd ⊢
      have B0 : B ≠ 0 := by
        intro h
        rw [h] at hd
        simp at hd
      have B0' : (B : ℝ) ≠ 0 := by exact_mod_cast B0
      rw [a0, Int.cast_zero, zero_add] at AB
      have q : pf true v / δ = p.R / B := by
        show v / δ = _
        rw [div_eq_div_iff h0 B0']
        linarith
      constructor
      · have := fd_err hv ⟨p.R * w.a, p.R * w.b, p.R * w.c, p.R * w.d⟩ B0
        rw [show pf true v * (ev4 v w / δ) = pf true v / δ * ev4 v w by ring, q]
        rw [show ev4 v ⟨p.R * w.a, p.R * w.b, p.R * w.c, p.R * w.d⟩ / (B : ℝ) = p.R / B * ev4 v w by
          unfold ev4
          push_cast
          ring] at this
        exact_mod_cast this
      · rw [q, abs_div, abs_of_pos R0]
        exact le_of_eq (by rw [Nat.cast_natAbs, Int.cast_abs])
  · have a1 : (A == 0) = false := by simpa using a0
    simp only [a1] at hd ⊢
    have m0 : 0 < A.natAbs - B.natAbs := by
      cases pole <;> simpa using hd
    obtain ⟨m, hm⟩ : ∃ m, m = A.natAbs - B.natAbs := ⟨_, rfl⟩
    rw [← hm] at m0
    have mr : (0 : ℝ) < m := by exact_mod_cast m0
    have big : (m : ℝ) ≤ |(p.R : ℝ) * δ| := by
      have e1 : (m : ℝ) + |(B : ℝ)| = |(A : ℝ)| := by
        have : m + B.natAbs = A.natAbs := by omega
        have : ((m + B.natAbs : ℕ) : ℝ) = (A.natAbs : ℕ) := by exact_mod_cast this
        push_cast [Nat.cast_natAbs] at this
        exact this
      have e2 : |(B : ℝ) * v| ≤ |(B : ℝ)| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) hv
      have e3 := abs_sub_abs_le_abs_add (A : ℝ) (B * v)
      rw [AB] at e3
      linarith
    have tv : |pf pole v| ≤ 1 := by cases pole <;> simp [pf, hv]
    have second : |pf pole v / δ| ≤ p.R / (m : ℕ) := by
      rw [abs_div, div_le_div_iff₀ (abs_pos.2 h0) mr]
      rw [abs_mul, abs_of_pos R0] at big
      calc |pf pole v| * m ≤ 1 * m := mul_le_mul_of_nonneg_right tv mr.le
        _ ≤ _ := by linarith
    have dv := V4.dv_err hv p.R A B w
    obtain ⟨q, hq⟩ : ∃ q, q = w.dv p.R A B := ⟨_, rfl⟩
    rw [← hq, AB] at dv
    have first : |ev4 v w / δ - ev4 v q.1| ≤ ((q.2 / m + 1 : ℕ) : ℝ) := by
      have e : ev4 v w / δ - ev4 v q.1 = (((p.R : ℤ) : ℝ) * ev4 v w - p.R * δ * ev4 v q.1) / (p.R * δ) := by
        push_cast
        field_simp
      rw [e, abs_div, div_le_iff₀ (mr.trans_le big)]
      have fl : q.2 < q.2 / m * m + m := Nat.lt_div_mul_add m0
      have fl2 : (q.2 : ℝ) ≤ ((q.2 / m + 1 : ℕ) : ℝ) * m := by
        have : q.2 ≤ (q.2 / m + 1) * m := by
          rw [add_mul, one_mul]
          exact fl.le
        exact_mod_cast this
      exact dv.trans (fl2.trans (mul_le_mul_of_nonneg_left big (Nat.cast_nonneg _)))
    rw [← hq, ← hm]
    cases pole with
    | false =>
      refine ⟨?_, second⟩
      show |1 * (ev4 v w / δ) - ev4 v q.1| ≤ _
      rw [one_mul]
      exact first
    | true =>
      refine ⟨?_, second⟩
      show |v * (ev4 v w / δ) - ev4 v ⟨0, q.1.a, q.1.b, q.1.c⟩| ≤ ((q.2 / m + 1 + q.1.d.natAbs : ℕ) : ℝ)
      have e : v * (ev4 v w / δ) - ev4 v ⟨0, q.1.a, q.1.b, q.1.c⟩ =
          v * (ev4 v w / δ - ev4 v q.1) + v * v * v * v * q.1.d := by
        unfold ev4
        push_cast
        ring
      have p4 : |v * v * v * v| ≤ 1 := by
        have : |v * v * v * v| = |v| ^ 4 := by
          simp only [abs_mul]
          ring
        rw [this]
        exact pow_le_one₀ (abs_nonneg _) hv
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul (v * v * v * v), Nat.cast_add (q.2 / m + 1), Nat.cast_natAbs, Int.cast_abs]
      exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hv).trans first)
        (mul_le_of_le_one_left (abs_nonneg _) p4)

/-! ### One row -/

theorem rVal_ok (hv : |v| ≤ 1) (hp : p.At n v) (hR : 0 < p.R) (pole : Bool) (sk : ℕ → Bool) (jc P : ℤ) :
    ∀ (l : List V4) (i0 : ℕ), (∀ k < l.length, (jc : ℝ) + ((i0 + k : ℕ) - P : ℤ) * n ≠ 0) →
    0 < (rVal p pole sk jc P i0 l).2.2 →
    |∑ k ∈ Finset.range l.length, (if sk (i0 + k) then 0 else
      pf pole v * (ev4 v (l.getD k V4.z) / (jc + ((i0 + k : ℕ) - P : ℤ) * n))) -
      ev4 v (rVal p pole sk jc P i0 l).1| ≤ ((rVal p pole sk jc P i0 l).2.1 : ℕ) ∧
    ∀ k < l.length, sk (i0 + k) = false →
      |pf pole v / (jc + ((i0 + k : ℕ) - P : ℤ) * n)| ≤ p.R / ((rVal p pole sk jc P i0 l).2.2 : ℕ)
  | [], i0, _, _ => by simp [rVal, ev4, V4.z]
  | w :: l, i0, h, hd => by
      have R0 : (0 : ℝ) < p.R := by exact_mod_cast hR
      have h' : ∀ k < l.length, (jc : ℝ) + ((i0 + 1 + k : ℕ) - P : ℤ) * n ≠ 0 := by
        intro k hk
        have := h (k + 1) (by simpa using hk)
        rwa [show i0 + (k + 1) = i0 + 1 + k by ring] at this
      have ih := rVal_ok hv hp hR pole sk jc P l (i0 + 1) h'
      have sm : ∀ F : ℕ → V4 → ℝ, ∑ k ∈ Finset.range (w :: l).length, F (i0 + k) ((w :: l).getD k V4.z) =
          ∑ k ∈ Finset.range l.length, F (i0 + 1 + k) (l.getD k V4.z) + F i0 w := by
        intro F
        rw [List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by rw [show i0 + (k + 1) = i0 + 1 + k by ring]
      rw [sm fun i x => if sk i then 0 else pf pole v * (ev4 v x / (jc + ((i : ℕ) - P : ℤ) * n))]
      obtain ⟨r, hr⟩ : ∃ r, r = rVal p pole sk jc P (i0 + 1) l := ⟨_, rfl⟩
      rw [← hr] at ih
      by_cases s : sk i0
      · have e : rVal p pole sk jc P i0 (w :: l) = r := by
          rw [rVal, hr]
          simp [s]
        rw [e] at hd ⊢
        obtain ⟨a, b⟩ := ih hd
        simp only [s, ite_true, add_zero]
        refine ⟨a, fun k hk ks => ?_⟩
        cases k with
        | zero => simp [s] at ks
        | succ k =>
          rw [show i0 + (k + 1) = i0 + 1 + k by ring] at ks ⊢
          exact b k (by simpa using hk) ks
      · obtain ⟨q, hq⟩ : ∃ q, q = wVal p pole jc ((i0 : ℤ) - P) w := ⟨_, rfl⟩
        have e : rVal p pole sk jc P i0 (w :: l) = (q.1.add r.1, q.2.1 + r.2.1, min q.2.2 r.2.2) := by
          rw [rVal, hr, hq]
          simp [s]
        rw [e] at hd ⊢
        have hd1 : 0 < q.2.2 := lt_of_lt_of_le hd (min_le_left _ _)
        have hd2 : 0 < r.2.2 := lt_of_lt_of_le hd (min_le_right _ _)
        obtain ⟨a, b⟩ := ih hd2
        have h0 := h 0 (by simp)
        rw [add_zero] at h0
        have wv := wVal_ok hv hp hR pole jc ((i0 : ℤ) - P) w h0 (by rwa [← hq])
        rw [← hq] at wv
        have s' : sk i0 = false := by simpa using s
        have mn : ∀ x : ℕ, min q.2.2 r.2.2 ≤ x → (p.R : ℝ) / x ≤ p.R / ((min q.2.2 r.2.2 : ℕ) : ℝ) := fun x hx =>
          div_le_div_of_nonneg_left R0.le (by exact_mod_cast hd) (by exact_mod_cast hx)
        constructor
        · simp only [s']
          show |_ + pf pole v * (ev4 v w / (jc + (((i0 : ℕ) : ℤ) - P : ℤ) * n)) - ev4 v (q.1.add r.1)| ≤
            ((q.2.1 + r.2.1 : ℕ) : ℝ)
          rw [ev4_add, Nat.cast_add]
          refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add wv.1 a))
          congr 1
          ring
        · intro k hk ks
          cases k with
          | zero =>
            rw [add_zero]
            exact wv.2.trans (mn _ (min_le_left _ _))
          | succ k =>
            rw [show i0 + (k + 1) = i0 + 1 + k by ring] at ks ⊢
            exact (b k (by simpa using hk) ks).trans (mn _ (min_le_right _ _))

/-! ### All rows -/

theorem nVal_ok (hv : |v| ≤ 1) (hp : p.At n v) (hR : 0 < p.R) (pole : Bool) (sk : ℕ → ℕ → Bool) (c P : ℤ)
    (h0 : ∀ j i : ℕ, i ≤ j → ((j - c : ℤ) : ℝ) + ((i : ℕ) - P : ℤ) * n ≠ 0) :
    ∀ (rs : List Row) (j0 : ℕ) (q : ℕ → ℝ[X]),
    (∀ k, (rget rs k).Has X (C v) l1 (j0 + k + 1) (q k)) →
    (nVal p pole sk c P j0 rs).2.2 = true →
    |∑ k ∈ Finset.range rs.length, ∑ i ∈ Finset.range (j0 + k + 1), (if sk (j0 + k) i then 0 else
      pf pole v * ((q k).coeff i / (((j0 + k : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n))) -
      ev4 v (nVal p pole sk c P j0 rs).1| ≤ ((nVal p pole sk c P j0 rs).2.1 : ℕ)
  | [], j0, q, _, _ => by simp [nVal, ev4, V4.z]
  | r :: l, j0, q, H, ok => by
      have R0 : (0 : ℝ) < p.R := by exact_mod_cast hR
      obtain ⟨s, hs⟩ : ∃ s, s = nVal p pole sk c P (j0 + 1) l := ⟨_, rfl⟩
      obtain ⟨u, hu⟩ : ∃ u, u = rVal p pole (sk j0) ((j0 : ℤ) - c) P 0 r.F := ⟨_, rfl⟩
      have e : nVal p pole sk c P j0 (r :: l) = (u.1.add s.1, u.2.1 + p.R * r.e / u.2.2 + 1 + s.2.1,
          s.2.2 && Nat.blt 0 u.2.2 && Nat.ble (j0 + 1) r.F.length) := by
        rw [hs, hu]
        rfl
      rw [e] at ok ⊢
      have ok' : (s.2.2 = true ∧ 0 < u.2.2) ∧ j0 + 1 ≤ r.F.length := by
        simpa [Nat.blt_eq, Nat.ble_eq] using ok
      obtain ⟨⟨o1, o2⟩, o3⟩ := ok'
      have hr : r.Has X (C v) l1 (j0 + 1) (q 0) := H 0
      have len : r.F.length = j0 + 1 := le_antisymm hr.ok.l o3
      have ih := nVal_ok hv hp hR pole sk c P h0 l (j0 + 1) (fun k => q (k + 1)) (fun k => by
        have := H (k + 1)
        rwa [show j0 + (k + 1) + 1 = j0 + 1 + k + 1 by ring] at this) (by rwa [← hs])
      rw [← hs] at ih
      have rv := rVal_ok hv hp hR pole (sk j0) ((j0 : ℤ) - c) P r.F 0 (fun k hk => by
        rw [zero_add]
        exact h0 j0 k (by omega)) (by rwa [← hu])
      rw [← hu, len] at rv
      simp only [zero_add] at rv
      obtain ⟨rv1, rv2⟩ := rv
      -- the error of the row
      have er : |∑ i ∈ Finset.range (j0 + 1), (if sk j0 i then 0 else
          pf pole v * ((q 0).coeff i / (((j0 : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n))) -
          ∑ i ∈ Finset.range (j0 + 1), (if sk j0 i then 0 else
          pf pole v * (ev4 v (r.F.getD i V4.z) / (((j0 : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n)))| ≤
          ((p.R * r.e / u.2.2 + 1 : ℕ) : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        have u0 : (0 : ℝ) < (u.2.2 : ℕ) := by exact_mod_cast o2
        have b2 : ∑ i ∈ Finset.range (j0 + 1), |(q 0).coeff i - ev4 v (r.F.getD i V4.z)| ≤ r.e := by
          have h2 := hr.h
          obtain ⟨g, hg⟩ : ∃ g, g = q 0 - eL X (C v) r.F := ⟨_, rfl⟩
          rw [← hg, l1_eq (M := g.natDegree + 1 + (j0 + 1)) (by omega)] at h2
          refine le_trans ?_ h2
          refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (by omega : j0 + 1 ≤ g.natDegree + 1 + (j0 + 1))) fun i _ _ => abs_nonneg _)
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hg, coeff_sub, coeff_eL]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum (g := fun i => |(q 0).coeff i - ev4 v (r.F.getD i V4.z)| * (p.R / (u.2.2 : ℕ)))
          fun i hi => ?_).trans ?_
        · by_cases s : sk j0 i
          · simp only [s, ite_true, sub_zero, abs_zero]
            positivity
          · have s' : sk j0 i = false := by simpa using s
            simp only [s']
            show |pf pole v * _ - pf pole v * _| ≤ _
            rw [show pf pole v * ((q 0).coeff i / ((((j0 : ℕ) : ℤ) - c : ℤ) + (((i : ℕ) : ℤ) - P : ℤ) * n)) -
              pf pole v * (ev4 v (r.F.getD i V4.z) / ((((j0 : ℕ) : ℤ) - c : ℤ) + (((i : ℕ) : ℤ) - P : ℤ) * n)) =
              ((q 0).coeff i - ev4 v (r.F.getD i V4.z)) *
              (pf pole v / ((((j0 : ℕ) : ℤ) - c : ℤ) + (((i : ℕ) : ℤ) - P : ℤ) * n)) by ring, abs_mul]
            exact mul_le_mul_of_nonneg_left (rv2 i (Finset.mem_range.1 hi) s') (abs_nonneg _)
        · rw [← Finset.sum_mul]
          refine (mul_le_mul_of_nonneg_right b2 (by positivity)).trans ?_
          have fl : p.R * r.e < p.R * r.e / u.2.2 * u.2.2 + u.2.2 := Nat.lt_div_mul_add o2
          have fl2 : ((p.R * r.e : ℕ) : ℝ) ≤ ((p.R * r.e / u.2.2 + 1 : ℕ) : ℝ) * (u.2.2 : ℕ) := by
            have : p.R * r.e ≤ (p.R * r.e / u.2.2 + 1) * u.2.2 := by
              rw [add_mul, one_mul]
              exact fl.le
            exact_mod_cast this
          rw [mul_div_assoc', div_le_iff₀ u0]
          refine le_trans (le_of_eq ?_) fl2
          push_cast
          ring
      rw [List.length_cons, Finset.sum_range_succ']
      obtain ⟨s1, hs1⟩ : ∃ x, x = ∑ k ∈ Finset.range l.length, ∑ i ∈ Finset.range (j0 + 1 + k + 1),
        (if sk (j0 + 1 + k) i then 0 else pf pole v * ((q (k + 1)).coeff i /
          (((j0 + 1 + k : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n))) := ⟨_, rfl⟩
      have e1 : ∑ k ∈ Finset.range l.length, ∑ i ∈ Finset.range (j0 + (k + 1) + 1),
        (if sk (j0 + (k + 1)) i then 0 else pf pole v * ((q (k + 1)).coeff i /
          (((j0 + (k + 1) : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n))) = s1 := by
        rw [hs1]
        exact Finset.sum_congr rfl fun k _ => by rw [show j0 + (k + 1) = j0 + 1 + k by ring]
      rw [← hs1] at ih
      rw [e1, add_zero]
      show |s1 + _ - ev4 v (u.1.add s.1)| ≤ ((u.2.1 + p.R * r.e / u.2.2 + 1 + s.2.1 : ℕ) : ℝ)
      rw [ev4_add]
      obtain ⟨x1, hx1⟩ : ∃ x, x = ∑ i ∈ Finset.range (j0 + 1), (if sk j0 i then 0 else
          pf pole v * ((q 0).coeff i / (((j0 : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n))) := ⟨_, rfl⟩
      obtain ⟨x2, hx2⟩ : ∃ x, x = ∑ i ∈ Finset.range (j0 + 1), (if sk j0 i then 0 else
          pf pole v * (ev4 v (r.F.getD i V4.z) / (((j0 : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n))) := ⟨_, rfl⟩
      rw [← hx1, ← hx2] at er
      rw [← hx2] at rv1
      rw [← hx1]
      have t := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add er rv1)) ih)
      rw [show s1 + x1 - (ev4 v u.1 + ev4 v s.1) = x1 - x2 + (x2 - ev4 v u.1) + (s1 - ev4 v s.1) by ring]
      refine t.trans (le_of_eq ?_)
      push_cast
      ring

/-! ### The value -/

theorem rget_out : ∀ (l : List Row) (j : ℕ), l.length ≤ j → rget l j = Row.zero
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (by simp)
  | _ :: l, j + 1, h => rget_out l j (by simpa using h)

theorem coeff_le1 (p : ℝ[X]) (k : ℕ) : |p.coeff k| ≤ l1 p := by
  have := coeff_le p (M := p.natDegree + 1 + k) (by omega) (fun i => if i = k then 1 else 0) (B := 1)
    (fun i _ => by split_ifs <;> simp) zero_le_one
  simp only [mul_ite, mul_one, mul_zero] at this
  rwa [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega))] at this

theorem row_word (rs : List Row) (j i : ℕ) {q : ℝ[X]} (h : (rget rs j).Has X (C v) l1 (j + 1) q) :
    (⟨row1 (word rs j i).1 (word rs j i).2, true⟩ : Sc).Is v (q.coeff i / dD) := fun _ => by
  refine has_one ?_
  rw [mul_div_cancel₀ _ d_pos.ne']
  have e : (word rs j i).1 = (rget rs j).F.getD i V4.z := by
    show (match (rget rs j).F.drop i with
      | [] => V4.z
      | w :: _ => w) = _
    generalize (rget rs j).F = l
    induction l generalizing i with
    | nil => simp
    | cons a l ih =>
      cases i with
      | zero => simp
      | succ i => simpa using ih i
  rw [e, ← coeff_eL, ← coeff_sub]
  exact (coeff_le1 _ _).trans h.h

/-- The share of the words that are left out. -/
noncomputable def skipped (n : ℝ) (c P : ℤ) (sk : ℕ → ℕ → Bool) (co : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range jJ, ∑ i ∈ Finset.range (j + 1), if sk j i then
    co j i / (((j : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n) else 0

set_option maxHeartbeats 800000 in
theorem Nm.Is.value (hn : 0 < n) (hv : |v| ≤ 1) (hp : p.At n v) (hR : 0 < p.R) {m : Nm} (h : m.Is n v S f)
    (hf : Continuous f) (hS : ∀ j i, S j i → i ≤ j) (c P : ℤ) {Q : ℝ} (hQ : Q = P * n + c + 3)
    (hJ : Q ≤ jJ + 2) (h0 : ∀ j i : ℕ, i ≤ j → ((j - c : ℤ) : ℝ) + ((i : ℕ) - P : ℤ) * n ≠ 0) (hg : m.g = true) :
    ∃ (V : ℝ) (co : ℕ → ℕ → ℝ), Fp Q (fun s => if s ≤ 1 then f s else 0) V ∧
      (∀ j i, co j i ≠ 0 → S j i) ∧
      (∀ j i, (⟨row1 (word m.rs j i).1 (word m.rs j i).2, true⟩ : Sc).Is v (co j i)) ∧
      ∀ (pole : Bool) (sk : ℕ → ℕ → Bool), (m.val p pole sk c P).Is v (pf pole v * (V - skipped n c P sk co)) := by
  by_cases hg2 : m.g = true
  swap
  · exact absurd hg hg2
  obtain ⟨ln, q, H, sup, app⟩ := h hg
  have d0 := d_pos
  have deg : ∀ j, (q j).natDegree < j + 1 := fun j => by
    by_contra c0
    have : (q j).coeff (q j).natDegree ≠ 0 := by
      intro z
      have z' : q j = 0 := leadingCoeff_eq_zero.1 z
      rw [z', natDegree_zero] at c0
      omega
    have := hS _ _ (sup _ _ this)
    omega
  obtain ⟨g, hG⟩ : ∃ g : ℝ → ℝ, g = fun s => f s - (∑ j ∈ Finset.range jJ, s ^ j * (q j).eval (s ^ n)) / dD :=
    ⟨_, rfl⟩
  have gc : Continuous g := by
    rw [hG]
    refine hf.sub (Continuous.div_const (continuous_finsetSum _ fun j _ => (continuous_id.pow j).mul ?_) _)
    exact (q j).continuous.comp (Real.continuous_rpow_const hn.le)
  obtain ⟨r, hr, rb⟩ := fp_rest (P := Q) (N := jJ) (C := m.ep / dD) hJ gc (fun s s0 s1 => by
    have := app s s0 s1
    rw [hG]
    show |f s - _ / (dD : ℝ)| ≤ _
    rw [show f s - (∑ j ∈ Finset.range jJ, s ^ j * (q j).eval (s ^ n)) / dD =
      ((dD : ℝ) * f s - ∑ j ∈ Finset.range jJ, s ^ j * (q j).eval (s ^ n)) / dD by field_simp, abs_div,
      abs_of_pos d0, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right this d0.le)
  have words := fp_sum (P := Q) (Finset.range jJ) (fun j t => ∑ i ∈ Finset.range (j + 1),
      (q j).coeff i / dD * FHTZeros.cut 1 ((j : ℝ) + i * n) t)
    (fun j => ∑ i ∈ Finset.range (j + 1), (q j).coeff i / dD * (1 / (((j : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n)))
    fun j _ => fp_sum _ _ _ fun i hi => by
      have h1 := h0 j i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      have e : ((j : ℝ) + i * n) + 3 - Q = ((j : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n := by
        rw [hQ]
        push_cast
        ring
      have := fp_cut (P := Q) (T := 1) (e := j + i * n) one_pos (fun k => h1 (by rw [← e, k]; ring))
      rw [e, Real.one_rpow] at this
      exact this.smul _
  have V := (words.add hr).congr (g := fun s => if s ≤ 1 then f s else 0) (fun s s0 => by
    by_cases s1 : s ≤ 1
    · simp only [FHTZeros.cut, s1, ite_true]
      have e : ∑ j ∈ Finset.range jJ, ∑ i ∈ Finset.range (j + 1), (q j).coeff i / dD * s ^ ((j : ℝ) + i * n) =
          (∑ j ∈ Finset.range jJ, s ^ j * (q j).eval (s ^ n)) / dD := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [eval_eq_sum_range' (deg j), Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.rpow_add s0, Real.rpow_natCast, mul_comm (i : ℝ) n, Real.rpow_mul s0.le, Real.rpow_natCast]
        ring
      rw [e, hG]
      ring
    · simp [FHTZeros.cut, s1])
  refine ⟨_, fun j i => (q j).coeff i / dD, V, fun j i k => sup j i fun z => k (by show (q j).coeff i / (dD : ℝ) = 0; rw [z, zero_div]),
    fun j i => row_word _ _ _ (H j), fun pole sk ok => ?_⟩
  have ok2 : (nVal p pole sk c P 0 m.rs).2.2 = true := by
    have : (m.g && (nVal p pole sk c P 0 m.rs).2.2) = true := ok
    rw [hg, Bool.true_and] at this
    exact this
  have nv := nVal_ok hv hp hR pole sk c P h0 m.rs 0 q (fun k => by rw [zero_add]; exact H k) ok2
  simp only [zero_add] at nv
  have z : ∀ j, m.rs.length ≤ j → q j = 0 := fun j hj => by
    have a := (H j).h
    have b := rget_out m.rs j hj
    rw [b] at a
    ext i
    have := (coeff_le1 (q j - eL X (C v) Row.zero.F) i).trans a
    simpa [Row.zero, eL] using this
  have big : ∑ j ∈ Finset.range jJ, ∑ i ∈ Finset.range (j + 1), (if sk j i then 0 else
      pf pole v * ((q j).coeff i / (((j : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n))) =
      ∑ j ∈ Finset.range m.rs.length, ∑ i ∈ Finset.range (j + 1), (if sk j i then 0 else
      pf pole v * ((q j).coeff i / (((j : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n))) := by
    refine (Finset.sum_subset (Finset.range_subset_range.2 ln) fun j _ hj => ?_).symm
    rw [z j (by simpa using hj)]
    simp
  rw [← big] at nv
  refine has_one ?_
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ j ∈ Finset.range jJ, ∑ i ∈ Finset.range (j + 1), (if sk j i then 0 else
      pf pole v * ((q j).coeff i / (((j : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n))) := ⟨_, rfl⟩
  rw [← hB] at nv
  have e : (dD : ℝ) * (pf pole v * ((∑ j ∈ Finset.range jJ, ∑ i ∈ Finset.range (j + 1),
      (q j).coeff i / dD * (1 / (((j : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n))) + r -
      skipped n c P sk fun j i => (q j).coeff i / dD)) = B + pf pole v * (dD * r) := by
    have : (dD : ℝ) * (pf pole v * ((∑ j ∈ Finset.range jJ, ∑ i ∈ Finset.range (j + 1),
      (q j).coeff i / dD * (1 / (((j : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n))) -
      skipped n c P sk fun j i => (q j).coeff i / dD)) = B := by
      rw [hB, skipped, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases k : sk j i = true
      · simp only [k, ite_true]
        ring
      · rw [ite_eq_right k, ite_eq_right k, sub_zero]
        field_simp
    rw [← this]
    ring
  rw [e]
  have tv : |pf pole v| ≤ 1 := by cases pole <;> simp [pf, hv]
  have r2 : |pf pole v * (dD * r)| ≤ m.ep := by
    rw [abs_mul, abs_mul, abs_of_pos d0]
    refine (mul_le_of_le_one_left (by positivity) tv).trans ?_
    rw [le_div_iff₀ d0] at rb
    linarith
  rw [show B + pf pole v * (dD * r) - ev4 v (nVal p pole sk c P 0 m.rs).1 =
    B - ev4 v (nVal p pole sk c P 0 m.rs).1 + pf pole v * (dD * r) by ring, Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add nv r2)

end FHTZeros.TM
