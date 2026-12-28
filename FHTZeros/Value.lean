import FHTZeros.Quot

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

/-! ### One row -/

theorem rVal_ok (hv : |v| ≤ 1) (hp : p.At n v) (hR : 0 < p.R) (pole : Bool) (sk : ℕ → Bool) (δ : ℕ → ℝ)
    (hδ : ∀ i, δ (i + 1) = δ i + n) : ∀ (K : ℕ) (l : List V4) (m : ℕ) (A B : ℤ) (T : ℕ), l.length ≤ K → nL l < hH →
    (A : ℝ) + B * v = p.R * δ m → (∀ k < K, δ (m + k) ≠ 0) → (T : ℤ) = pkL l + (off K : ℕ) →
    (rVal pole sk p.R p.N0 p.W K m A B T).2.2.2.2 = true →
    ∃ y : V7, (((rVal pole sk p.R p.N0 p.W K m A B T).1 : ℕ) : ℤ) - ((rVal pole sk p.R p.N0 p.W K m A B T).2.1 : ℕ) =
        ev7 (bB : ℤ) y ∧ y.n ≤ nL l * (4 * (rVal pole sk p.R p.N0 p.W K m A B T).2.2.2.1) ∧
      |∑ k ∈ Finset.range K, (if sk (m + k) then 0 else pf pole v * (dD * (ev4 v (l.getD k V4.z) / δ (m + k)))) - ev7 v y| ≤
        (nL l : ℝ) * ((rVal pole sk p.R p.N0 p.W K m A B T).2.2.1 : ℕ) ∧
      ∀ k < K, sk (m + k) = false → |pf pole v * (dD / δ (m + k))| ≤ ((rVal pole sk p.R p.N0 p.W K m A B T).2.2.2.1 : ℕ)
  | 0, l, m, A, B, T, _, _, _, _, _, _ => ⟨V7.z, by simp [rVal, ev7_z], by simp [V7.n, V7.z], by simp [rVal, ev7_z], by simp⟩
  | K + 1, l, m, A, B, T, h, hn, hA, h0, hT, ok => by
      -- the first word, or 0
      obtain ⟨w, l', lw, ll, hl, nw, ge⟩ : ∃ (w : V4) (l' : List V4), pkL l = pk4 w + (bB7 : ℤ) * pkL l' ∧ l'.length ≤ K ∧
          nL l = w.n + nL l' ∧ w.n < hH ∧ (l.getD 0 V4.z = w ∧ ∀ k, l.getD (k + 1) V4.z = l'.getD k V4.z) := by
        cases l with
        | nil => exact ⟨V4.z, [], by simp [pkL, pk4, V4.z], by simp, by simp [nL, V4.n, V4.z], by simp [V4.n, V4.z, hH], by simp, by simp⟩
        | cons w l =>
          have e : w.n + nL l < hH := by simpa [nL] using hn
          exact ⟨w, l, rfl, by simpa using h, by simp [nL], by omega, by simp, by simp⟩
      obtain ⟨p1, p2⟩ := peel nw (q := pkL l' + (off K : ℕ)) (T := T) (by
        rw [hT, lw]
        simp only [off]
        push_cast
        ring)
      have at' : (p.R : ℝ) * n = p.N0 + p.W * v := hp
      have hA' : ((A + p.N0 : ℤ) : ℝ) + ((B + p.W : ℤ) : ℝ) * v = p.R * δ (m + 1) := by
        rw [hδ]
        push_cast
        linear_combination hA - at'
      obtain ⟨r, hr⟩ : ∃ r, r = rVal pole sk p.R p.N0 p.W K (m + 1) (A + p.N0) (B + p.W) (Nat.shiftRight T (sM 1)) := ⟨_, rfl⟩
      have ih := rVal_ok hv hp hR pole sk δ hδ K l' (m + 1) (A + p.N0) (B + p.W) (Nat.shiftRight T (sM 1)) ll (by omega) hA'
        (fun k hk => by
          have := h0 (k + 1) (by omega)
          rwa [show m + (k + 1) = m + 1 + k by ring] at this) p2
      rw [← hr] at ih
      have sm : ∀ F : ℕ → V4 → ℝ, ∑ k ∈ Finset.range (K + 1), F (m + k) (l.getD k V4.z) =
          ∑ k ∈ Finset.range K, F (m + 1 + k) (l'.getD k V4.z) + F m w := by
        intro F
        rw [Finset.sum_range_succ', ge.1, add_zero]
        refine congrArg (fun x : ℝ => x + F m w) (Finset.sum_congr rfl fun k _ => ?_)
        rw [ge.2, show m + (k + 1) = m + 1 + k by ring]
      rw [sm fun i x => if sk i then 0 else pf pole v * (dD * (ev4 v x / δ i))]
      by_cases s : sk m = true
      · have e : rVal pole sk p.R p.N0 p.W (K + 1) m A B T = r := by
          rw [hr, rVal]
          simp only [s]
          rfl
        rw [e] at ok ⊢
        obtain ⟨y, y1, y2, y3, y4⟩ := ih ok
        refine ⟨y, y1, y2.trans (Nat.mul_le_mul_right _ (by omega)), ?_, fun k hk ks => ?_⟩
        · simp only [s, ite_true, add_zero]
          refine y3.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
          exact_mod_cast (by omega : nL l' ≤ nL l)
        · cases k with
          | zero => rw [add_zero, s] at ks; exact absurd ks (by simp)
          | succ k =>
            rw [show m + (k + 1) = m + 1 + k by ring] at ks ⊢
            exact y4 k (by omega) ks
      · have s' : sk m = false := by simpa only [Bool.not_eq_true] using s
        obtain ⟨q, hq⟩ : ∃ q, q = vR pole p.R A B := ⟨_, rfl⟩
        have e : rVal pole sk p.R p.N0 p.W (K + 1) m A B T = (lo (sM 1) T * q.1 + off1 * q.2.1 + r.1,
            lo (sM 1) T * q.2.1 + off1 * q.1 + r.2.1, q.2.2.1 + r.2.2.1, dD * p.R / q.2.2.2 + 1 + r.2.2.2.1,
            and (Nat.blt 0 q.2.2.2) r.2.2.2.2) := by
          rw [hr, hq, rVal]
          simp only [s']
          rfl
        rw [e] at ok ⊢
        have ok' : 0 < q.2.2.2 ∧ r.2.2.2.2 = true := by simpa [Nat.blt_eq] using ok
        obtain ⟨y, y1, y2, y3, y4⟩ := ih ok'.2
        obtain ⟨u, u1, u2, u3, u4⟩ := vR_ok hv pole hR hA (by simpa using h0 0 (by omega)) (by rw [← hq]; exact ok'.1)
        rw [← hq] at u1 u2 u3 u4
        dsimp only
        refine ⟨(w.mul u).add y, ?_, ?_, ?_, ?_⟩
        · rw [ev7_add, ev7_mul, ← y1, ← pk4_ev, ← pk4_ev, ← u1]
          push_cast
          rw [p1]
          ring
        · refine (V7.n_add _ _).trans ?_
          rw [hl]
          have a := (V4.n_mul w u).trans (Nat.mul_le_mul_left _ u3)
          have b := Nat.mul_le_mul_left w.n (show 4 * (dD * p.R / q.2.2.2) ≤ 4 * (dD * p.R / q.2.2.2 + 1 + r.2.2.2.1) by omega)
          have c := Nat.mul_le_mul_left (nL l') (show 4 * r.2.2.2.1 ≤ 4 * (dD * p.R / q.2.2.2 + 1 + r.2.2.2.1) by omega)
          rw [add_mul]
          omega
        · simp only [s']
          rw [ev7_add, ev7_mul]
          have a : |pf pole v * (dD * (ev4 v w / δ m)) - ev4 v w * ev4 v u| ≤ w.n * (q.2.2.1 : ℕ) := by
            rw [show pf pole v * (dD * (ev4 v w / δ m)) - ev4 v w * ev4 v u = ev4 v w * (pf pole v * (dD / δ m) - ev4 v u) by ring, abs_mul]
            exact mul_le_mul ((size_real (x := 0) (by simp) hv).ev4 w) u2 (abs_nonneg _) (Nat.cast_nonneg _)
          have b : (nL l : ℝ) = w.n + nL l' := by rw [hl]; push_cast; ring
          show |_ + pf pole v * (dD * (ev4 v w / δ m)) - _| ≤ _
          rw [b]
          have c1 : (0 : ℝ) ≤ (w.n : ℝ) * (r.2.2.1 : ℕ) := by positivity
          have c2 : (0 : ℝ) ≤ (nL l' : ℝ) * (q.2.2.1 : ℕ) := by positivity
          refine le_trans (le_of_eq ?_) (((abs_add_le _ _).trans (add_le_add a y3)).trans ?_)
          · congr 1
            ring
          · push_cast
            linarith
        · intro k hk ks
          cases k with
          | zero =>
            rw [add_zero]
            refine u4.trans ?_
            exact_mod_cast (by omega : dD * p.R / q.2.2.2 + 1 ≤ dD * p.R / q.2.2.2 + 1 + r.2.2.2.1)
          | succ k =>
            rw [show m + (k + 1) = m + 1 + k by ring] at ks ⊢
            refine (y4 k (by omega) ks).trans ?_
            exact_mod_cast (by omega : r.2.2.2.1 ≤ dD * p.R / q.2.2.2 + 1 + r.2.2.2.1)

/-! ### All rows -/

theorem nVal_ok (hv : |v| ≤ 1) (hp : p.At n v) (hR : 0 < p.R) (pole : Bool) (sk : ℕ → ℕ → Bool) (c P : ℤ)
    (h0 : ∀ j i : ℕ, i ≤ j → ((j - c : ℤ) : ℝ) + ((i : ℕ) - P : ℤ) * n ≠ 0) :
    ∀ (rs : List Row) (j0 : ℕ) (A : ℤ) (q : ℕ → ℝ[X]), A = (j0 - c) * p.R →
    (∀ k, (rget rs k).Has X (C v) l1 (j0 + k + 1) (q k)) →
    (nVal p pole sk P j0 A rs).2.2.2.2 = true → 4 * (nVal p pole sk P j0 A rs).2.2.2.1 < hH →
    ∃ y : V7, (((nVal p pole sk P j0 A rs).1 : ℕ) : ℤ) - ((nVal p pole sk P j0 A rs).2.1 : ℕ) = ev7 (bB : ℤ) y ∧
      y.n ≤ 4 * (nVal p pole sk P j0 A rs).2.2.2.1 ∧
      |∑ k ∈ Finset.range rs.length, ∑ i ∈ Finset.range (j0 + k + 1), (if sk (j0 + k) i then 0 else
        pf pole v * (dD * ((q k).coeff i / (((j0 + k : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n)))) - ev7 v y| ≤
        ((nVal p pole sk P j0 A rs).2.2.1 : ℕ)
  | [], j0, A, q, _, _, _, _ => ⟨V7.z, by simp [nVal, ev7_z], by simp [V7.n, V7.z], by simp [nVal, ev7_z]⟩
  | r :: l, j0, A, q, hA, H, ok, sz => by
      have R0 : (0 : ℝ) < p.R := by exact_mod_cast hR
      obtain ⟨s, hs⟩ : ∃ s, s = nVal p pole sk P (j0 + 1) (A + (p.R : ℕ)) l := ⟨_, rfl⟩
      obtain ⟨T, hT⟩ : ∃ T, T = (r.P + (off (j0 + 1) : ℕ)).toNat := ⟨_, rfl⟩
      obtain ⟨u, hu⟩ : ∃ u, u = rVal pole (sk j0) p.R p.N0 p.W (j0 + 1) 0 (A - P * p.N0) (-(P * p.W)) T := ⟨_, rfl⟩
      have e : nVal p pole sk P j0 A (r :: l) = (u.1 + s.1, u.2.1 + s.2.1, r.n * u.2.2.1 + r.e * u.2.2.2.1 + s.2.2.1,
          r.n * (u.2.2.2.1 + 1) + s.2.2.2.1, and u.2.2.2.2 s.2.2.2.2) := by
        rw [hs, hu, hT]
        rfl
      rw [e] at ok sz ⊢
      dsimp only at sz ⊢
      have ok' : u.2.2.2.2 = true ∧ s.2.2.2.2 = true := by simpa using ok
      have hr : r.Has X (C v) l1 (j0 + 1) (q 0) := H 0
      have nr : r.n < hH := by nlinarith
      obtain ⟨y, y1, y2, y3⟩ := nVal_ok hv hp hR pole sk c P h0 l (j0 + 1) (A + (p.R : ℕ)) (fun k => q (k + 1)) (by
        rw [hA]
        push_cast
        ring) (fun k => by
        have := H (k + 1)
        rwa [show j0 + (k + 1) + 1 = j0 + 1 + k + 1 by ring] at this) (by rw [← hs]; exact ok'.2) (by rw [← hs]; omega)
      rw [← hs] at y1 y2 y3
      obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℝ, δ = fun i => (((j0 : ℕ) - c : ℤ) : ℝ) + ((i : ℕ) - P : ℤ) * n := ⟨_, rfl⟩
      obtain ⟨z, z1, z2, z3, z4⟩ := rVal_ok hv hp hR pole (sk j0) δ (fun i => by rw [hδ]; push_cast; ring) (j0 + 1) r.F 0
        (A - P * p.N0) (-(P * p.W)) T hr.ok.l (hr.ok.n.trans_lt nr) (by
          have at' : (p.R : ℝ) * n = p.N0 + p.W * v := hp
          rw [hδ, hA]
          push_cast
          linear_combination (P : ℝ) * at') (fun k hk => by
          rw [hδ, zero_add]
          exact h0 j0 k (by omega)) (by
          rw [hT, Int.toNat_of_nonneg (hr.ok.pk.pos nr).1, hr.ok.P]) (by rw [← hu]; exact ok'.1)
      rw [← hu] at z1 z2 z3 z4
      simp only [zero_add] at z3 z4
      refine ⟨z.add y, ?_, ?_, ?_⟩
      · rw [ev7_add, ← y1, ← z1]
        push_cast
        ring
      · refine (V7.n_add _ _).trans ?_
        have := z2.trans (Nat.mul_le_mul_right _ hr.ok.n)
        nlinarith
      -- the error of the row
      have er : |∑ i ∈ Finset.range (j0 + 1), (if sk j0 i then 0 else pf pole v * (dD * ((q 0).coeff i / δ i))) -
          ∑ i ∈ Finset.range (j0 + 1), (if sk j0 i then 0 else pf pole v * (dD * (ev4 v (r.F.getD i V4.z) / δ i)))| ≤
          (r.e : ℝ) * (u.2.2.2.1 : ℕ) := by
        rw [← Finset.sum_sub_distrib]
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
        refine (Finset.sum_le_sum (g := fun i => |(q 0).coeff i - ev4 v (r.F.getD i V4.z)| * (u.2.2.2.1 : ℕ))
          fun i hi => ?_).trans ?_
        · by_cases s : sk j0 i = true
          · simp only [s, ite_true, sub_zero, abs_zero]
            positivity
          · have s' : sk j0 i = false := by simpa only [Bool.not_eq_true] using s
            simp only [s']
            show |pf pole v * _ - pf pole v * _| ≤ _
            rw [show pf pole v * (dD * ((q 0).coeff i / δ i)) - pf pole v * (dD * (ev4 v (r.F.getD i V4.z) / δ i)) =
              ((q 0).coeff i - ev4 v (r.F.getD i V4.z)) * (pf pole v * (dD / δ i)) by ring, abs_mul]
            exact mul_le_mul_of_nonneg_left (z4 i (Finset.mem_range.1 hi) s') (abs_nonneg _)
        · rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right b2 (Nat.cast_nonneg _)
      rw [List.length_cons, Finset.sum_range_succ']
      obtain ⟨s1, hs1⟩ : ∃ x, x = ∑ k ∈ Finset.range l.length, ∑ i ∈ Finset.range (j0 + 1 + k + 1),
        (if sk (j0 + 1 + k) i then 0 else pf pole v * (dD * ((q (k + 1)).coeff i /
          (((j0 + 1 + k : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n)))) := ⟨_, rfl⟩
      have e1 : ∑ k ∈ Finset.range l.length, ∑ i ∈ Finset.range (j0 + (k + 1) + 1),
        (if sk (j0 + (k + 1)) i then 0 else pf pole v * (dD * ((q (k + 1)).coeff i /
          (((j0 + (k + 1) : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n)))) = s1 := by
        rw [hs1]
        exact Finset.sum_congr rfl fun k _ => by rw [show j0 + (k + 1) = j0 + 1 + k by ring]
      rw [← hs1] at y3
      rw [e1, add_zero, ev7_add]
      obtain ⟨x1, hx1⟩ : ∃ x, x = ∑ i ∈ Finset.range (j0 + 1), (if sk j0 i then 0 else
          pf pole v * (dD * ((q 0).coeff i / δ i))) := ⟨_, rfl⟩
      obtain ⟨x2, hx2⟩ : ∃ x, x = ∑ i ∈ Finset.range (j0 + 1), (if sk j0 i then 0 else
          pf pole v * (dD * (ev4 v (r.F.getD i V4.z) / δ i))) := ⟨_, rfl⟩
      have x1' : ∑ i ∈ Finset.range (j0 + 1), (if sk j0 i then 0 else
          pf pole v * (dD * ((q 0).coeff i / (((j0 : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n)))) = x1 := by
        rw [hx1, hδ]
      rw [← hx1, ← hx2] at er
      rw [← hx2] at z3
      rw [x1']
      have nn : (nL r.F : ℝ) * (u.2.2.1 : ℕ) ≤ r.n * (u.2.2.1 : ℕ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hr.ok.n) (Nat.cast_nonneg _)
      have t := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add er (z3.trans nn))) y3)
      rw [show s1 + x1 - (ev7 v z + ev7 v y) = x1 - x2 + (x2 - ev7 v z) + (s1 - ev7 v y) by ring]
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
  obtain ⟨u, hu⟩ : ∃ u, u = nVal p pole sk P 0 (-(c * (p.R : ℕ))) m.rs := ⟨_, rfl⟩
  have ok2 : u.2.2.2.2 = true ∧ 4 * u.2.2.2.1 < hH := by
    have : (m.g && u.2.2.2.2 && Nat.blt (4 * u.2.2.2.1) hH) = true := by
      rw [hu]
      exact ok
    rw [hg, Bool.true_and] at this
    simpa [Nat.blt_eq] using this
  obtain ⟨y, y1, y2, nv⟩ := nVal_ok hv hp hR pole sk c P h0 m.rs 0 (-(c * (p.R : ℕ))) q (by push_cast; ring)
    (fun k => by rw [zero_add]; exact H k) (by rw [← hu]; exact ok2.1) (by rw [← hu]; exact ok2.2)
  rw [← hu] at y1 y2 nv
  simp only [zero_add] at nv
  have z : ∀ j, m.rs.length ≤ j → q j = 0 := fun j hj => by
    have a := (H j).h
    have b := rget_out m.rs j hj
    rw [b] at a
    ext i
    have := (coeff_le1 (q j - eL X (C v) Row.zero.F) i).trans a
    simpa [Row.zero, eL] using this
  have big : ∑ j ∈ Finset.range jJ, ∑ i ∈ Finset.range (j + 1), (if sk j i then 0 else
      pf pole v * (dD * ((q j).coeff i / (((j : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n)))) =
      ∑ j ∈ Finset.range m.rs.length, ∑ i ∈ Finset.range (j + 1), (if sk j i then 0 else
      pf pole v * (dD * ((q j).coeff i / (((j : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n)))) := by
    refine (Finset.sum_subset (Finset.range_subset_range.2 ln) fun j _ hj => ?_).symm
    rw [z j (by simpa using hj)]
    simp
  rw [← big] at nv
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ j ∈ Finset.range jJ, ∑ i ∈ Finset.range (j + 1), (if sk j i then 0 else
      pf pole v * ((q j).coeff i / (((j : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n))) := ⟨_, rfl⟩
  have dB : ∑ j ∈ Finset.range jJ, ∑ i ∈ Finset.range (j + 1), (if sk j i then 0 else
      pf pole v * (dD * ((q j).coeff i / (((j : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n)))) = dD * B := by
    rw [hB, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases k : sk j i = true
    · simp only [k, ite_true, mul_zero]
    · rw [ite_eq_right k, ite_eq_right k]
      ring
  rw [dB] at nv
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
  have tv : |pf pole v| ≤ 1 := by cases pole <;> simp [pf, hv]
  have r2 : |pf pole v * (dD * r)| ≤ m.ep := by
    rw [abs_mul, abs_mul, abs_of_pos d0]
    refine (mul_le_of_le_one_left (by positivity) tv).trans ?_
    rw [le_div_iff₀ d0] at rb
    linarith
  have rep : Rep (0 : ℝ) v 1 y.n (Int.subNatNat u.1 u.2.1) (ev7 v y) :=
    ⟨[y], by simp, by simp [nL7], by rw [Int.subNatNat_eq_coe, y1]; simp [eL7], by simp [eL7]⟩
  have fin := Rep.mk (e := u.2.2.1 + dD * m.ep) (size_real (x := 0) (by simp) hv) rep (y2.trans_lt ok2.2)
    (p := (dD : ℝ) * (pf pole v * ((∑ j ∈ Finset.range jJ, ∑ i ∈ Finset.range (j + 1),
      (q j).coeff i / dD * (1 / (((j : ℕ) - c : ℤ) + ((i : ℕ) - P : ℤ) * n))) + r -
      skipped n c P sk fun j i => (q j).coeff i / dD))) (by
    rw [e, show (dD : ℝ) * (B + pf pole v * (dD * r)) - ev7 v y = dD * B - ev7 v y + dD * (pf pole v * (dD * r)) by ring,
      Nat.cast_add, Nat.cast_mul]
    refine (abs_add_le _ _).trans (add_le_add nv ?_)
    rw [abs_mul, abs_of_pos d0]
    exact mul_le_mul_of_nonneg_left r2 d0.le)
  rw [hu] at fin
  exact fin

end FHTZeros.TM
