import FHTZeros.FiveChain
import FHTZeros.Quart

/-!
# The value of C₅

`five_value`: the number of the program is C₅ in the scaled units.
-/

namespace FHTZeros.TM
open Polynomial Set MeasureTheory Filter Topology FHTNum
set_option linter.unusedVariables false

variable {n v : ℝ} {f : Five}

theorem Sc.add_g {a b : Sc} (h : (a.add b).g = true) : a.g = true ∧ b.g = true := by simpa [Sc.add] using h
theorem Sc.mul_g {a b : Sc} (h : (a.mul b).g = true) : a.g = true ∧ b.g = true :=
  (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1)
theorem Sc.sm_g {a : Sc} {k : ℤ} (h : (a.sm k).g = true) : a.g = true := h
theorem Sc.nu_g {a : Sc} {q : Bool} (h : (a.nu q).g = true) : a.g = true := by
  cases q <;> simpa [Sc.nu] using h
theorem Nm.val_g {p : Pl} {q : Bool} {sk : ℕ → ℕ → Bool} {c P : ℤ} {m : Nm} (h : (m.val p q sk c P).g = true) :
    m.g = true := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).1
theorem Fm.int_g {p : Pl} {ka kb : ℕ} {A : List V4} {G : Fm} (h : (Fm.int p ka kb A G).g = true) :
    G.g = true := (Bool.and_eq_true_iff.1 h).1

attribute [local irreducible] Nm.pr Nm.mul Nm.add Nm.sm Nm.cst Nm.at1 Nm.exp Nm.val Nm.sc Fm.tl Fm.lg Fm.pr Fm.mul
  Fm.add Fm.sm Fm.sc Fm.int Fm.at1 Fm.one Sc.mul Sc.add Sc.sm Sc.dbl Sc.nu Pl.co cFive

/-! ### The part far out -/

/-- The share of s > 1. -/
noncomputable def far (n Q : ℝ) (k : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∫ s in Ioi (1 : ℝ), s ^ 2 * (s ^ (-Q) * ht n k φ s)

theorem FI.int (hn : 0 < n) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) {l Q : ℝ} {k ka kb : ℕ} {A : List V4} {G : Fm}
    {φ : ℝ → ℝ} (hG : FI n v l k G φ) (hc : Continuous φ) (e : (ka : ℝ) * n + kb + 2 + l = Q - 2)
    (q : (Fm.int p ka kb A G).g = true) :
    (Fm.int p ka kb A G).Is v (far n Q k φ) ∧
      Fp Q (fun s => if s ≤ 1 then 0 else ht n k φ s) (far n Q k φ) := by
  have c := ht_cont hc n k
  have E : ∀ s ∈ Ioi (1 : ℝ), s ^ (-((ka : ℝ) * n + kb) - 2) * (ht n k φ s / s ^ l) =
      s ^ 2 * (s ^ (-Q) * ht n k φ s) := by
    intro s hs
    have s0 : (0 : ℝ) < s := one_pos.trans hs
    have : s ^ (-((ka : ℝ) * n + kb) - 2) = s ^ 2 * s ^ (-Q) * s ^ l := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_add s0, ← Real.rpow_add s0]
      congr 1
      push_cast
      linarith
    rw [this]
    have := (Real.rpow_pos_of_pos s0 l).ne'
    field_simp
  refine ⟨(Fm.Is.int hv hn hp hG c).congr (setIntegral_congr_fun measurableSet_Ioi E), fp_far ?_⟩
  exact IntegrableOn.congr_fun (far_int hv hG c (Fm.int_g q) (σ := (ka : ℝ) * n + kb) (by positivity)) E
    measurableSet_Ioi

/-! ### The numbers in front -/

noncomputable def vP2 (n : ℝ) : ℝ := 4 * (Real.cos (3 * (Real.pi * n)) * intB n) +
  2 * (Real.cos (2 * (Real.pi * n)) * (Kg n * (Kg n * Kg n)))
noncomputable def vP1 (n : ℝ) : ℝ := 4 * (Real.cos (Real.pi * n) * Kg n)
noncomputable def vC (n : ℝ) : ℝ := vP2 n * (Kg n * Kg n) + 2 * (vP1 n * (Kg n * intB n)) + dFive n
noncomputable def vO (n : ℝ) : ℝ := 16 * (Kg n * (intB n * Real.cos (Real.pi * n))) +
  4 * (Kg n * Kg n * (Kg n * Kg n))

theorem cP2_is (hv : |v| ≤ 1) (h : FiveIs n v f) : SI n v 3 (cP2 f) (vP2 n) :=
  (SI.add hv (SI.sm hv 4 (SI.mul hv h.c3 h.I)) (SI.sm hv 2 (SI.mul hv h.c2 (h.K.mul hv (h.K.mul hv h.K))))).congr (by
    unfold vP2
    push_cast
    ring)
theorem cP1_is (hv : |v| ≤ 1) (h : FiveIs n v f) : SI n v 1 (cP1 f) (vP1 n) :=
  (SI.sm hv 4 (SI.mul hv h.c1 h.K)).congr (by
    unfold vP1
    push_cast
    ring)
theorem cCon_is (hv : |v| ≤ 1) (h : FiveIs n v f) : SI n v 5 (cCon f) (vC n) :=
  have a : SI n v 5 _ (vP2 n * (Kg n * Kg n)) := SI.mul hv (cP2_is hv h) (h.K.mul hv h.K)
  have b : SI n v 5 _ (vP1 n * (Kg n * intB n)) := SI.mul hv (cP1_is hv h) (h.K.mul hv h.I)
  (SI.add hv (SI.add hv a (SI.sm hv 2 b)) (SI.sm hv (-1) h.I3)).congr (by
    unfold vC
    push_cast
    ring)
theorem cO_is (hv : |v| ≤ 1) (h : FiveIs n v f) : SI n v 4 (cO f) (vO n) :=
  have a : SI n v 4 _ (Kg n * (intB n * Real.cos (Real.pi * n))) := h.K.mul hv (h.I.mul hv h.c1)
  (SI.add hv (SI.sm hv 16 a) (SI.sm hv 4 ((h.K.mul hv h.K).mul hv (h.K.mul hv h.K)))).congr (by
    unfold vO
    push_cast
    ring)

/-! ### Near the bang -/

noncomputable def vW (n t : ℝ) : ℝ :=
  gg n t * (gg n t * (gam n t * del n t + -1 * muu n t) + -2 * lam n t)
noncomputable def vF (n t : ℝ) : ℝ :=
  up t * (vP2 n * (gam n t * gam n t) + vP1 n * vW n t + nuu n t + vC n)
noncomputable def vH (n t : ℝ) : ℝ := up t * gam n t

theorem cW1_is (h0 : 0 < n) (hv : |v| ≤ 1) (h : FiveIs n v f) : NI n v 2 (Cl 2 0)
    ((f.gam.mul f.del).add (f.mu.sm (-1))) fun t => gam n t * del n t + ((-1 : ℤ) : ℝ) * muu n t :=
  NI.add hv (NI.mul h0 hv h.gam h.del) (NI.sm hv (-1) h.mu)

theorem cW2_is (h0 : 0 < n) (hv : |v| ≤ 1) (h : FiveIs n v f) : NI n v 4 (Cl 2 0)
    (f.gg.mul ((f.gg.mul ((f.gam.mul f.del).add (f.mu.sm (-1)))).add (f.lam.sm (-2)))) (vW n) := by
  have a : NI n v 3 (Cl 2 0) _ _ := NI.mul h0 hv h.gg (cW1_is h0 hv h)
  have b : NI n v 4 (Cl 2 0) _ _ := NI.mul h0 hv h.gg (NI.add hv a (NI.sm hv (-2) h.lam))
  refine b.congr fun t _ => ?_
  unfold vW
  push_cast
  ring

theorem cF_is (h0 : 0 < n) (hv : |v| ≤ 1) (h : FiveIs n v f) : NI n v 5 Sk (cF f) (vF n) := by
  have a0 : NI n v 2 (Cl 2 0) _ _ := NI.mul h0 hv h.gam h.gam
  have a : NI n v (3 + 2) (Cl 2 0) _ _ := NI.sc h0 hv (cP2_is hv h) a0
  have b : NI n v (1 + 4) (Cl 2 0) _ _ := NI.sc h0 hv (cP1_is hv h) (cW2_is h0 hv h)
  have i : NI n v 5 (Cl 2 0) _ _ := NI.add hv (NI.add hv a b) h.nu
  have i' : NI n v 5 Sk _ _ := i.mono fun j m q => ⟨by have := q.1; omega, q.2⟩
  have c : NI n v 5 Sk _ fun _ => vC n := Nm.is_cst (S := Sk) hv (cCon_is hv h) ⟨by norm_num, le_rfl⟩
  have j : NI n v 5 Sk _ _ := NI.add hv i' c
  have k : Nm.Is n v Sk (cF f) fun s => ht n 0 up s * ht n 5 _ s :=
    Nm.Is.mul (S'' := Sk) h0 hv h.up j fun a b c d q r => by
      have q' : b = 0 := q
      obtain ⟨r1, r2⟩ := r
      constructor <;> omega
  refine Nm.Is.congr k fun s _ _ => ?_
  rw [ht_mul]
  rfl

theorem cH_is (h0 : 0 < n) (hv : |v| ≤ 1) (h : FiveIs n v f) : NI n v 1 (Cl 1 0) (cH f) (vH n) :=
  (Nm.Is.mul (S'' := Cl 1 0) h0 hv h.up h.gam fun a b c d q r => by
    have q' : b = 0 := q
    obtain ⟨r1, r2⟩ := r
    constructor <;> omega).congr fun s _ _ => ht_mul n 0 1 _ _ s

theorem vF_cont (h0 : 0 < n) (h1 : n < 1) : Continuous (vF n) := by
  have a := gam_cont h0
  have b := gg_cont h0
  have c := del_cont h0
  have d := lam_cont h0
  have e := muu_cont h0
  have g : Continuous (nuu n) := prim_cont (ex_cont.mul (cThree_po h0 h1).1)
  have u := up_cont
  unfold vF vW
  fun_prop
theorem vH_cont (h0 : 0 < n) : Continuous (vH n) := up_cont.mul (gam_cont h0)

/-- No word meets the exponent of the divergence. -/
theorem no_word (h0 : 0 < n) (h1 : n < 1) (hF : Free [2, 3, 4, 5] n) (j i : ℕ) (hij : i ≤ j) :
    ((((j : ℕ) : ℤ) - 2 : ℤ) : ℝ) + ((((i : ℕ) : ℤ) - 5 : ℤ) : ℝ) * n ≠ 0 := by
  intro e
  have hk : (5 - i) * n = (((j : ℤ) - 2 : ℤ) : ℝ) := by
    push_cast at e ⊢
    linarith
  by_cases i5 : 5 ≤ i
  · have a : (5 : ℝ) ≤ i := by exact_mod_cast i5
    have b : (i : ℝ) ≤ j := by exact_mod_cast hij
    push_cast at hk
    nlinarith
  · have i6 : i < 5 := by omega
    interval_cases i
    · exact hF 5 (by simp) ((j : ℤ) - 2) (by push_cast at hk ⊢; linarith)
    · exact hF 4 (by simp) ((j : ℤ) - 2) (by push_cast at hk ⊢; linarith)
    · exact hF 3 (by simp) ((j : ℤ) - 2) (by push_cast at hk ⊢; linarith)
    · exact hF 2 (by simp) ((j : ℤ) - 2) (by push_cast at hk ⊢; linarith)
    · have a : (0 : ℝ) < (((j : ℤ) - 2 : ℤ) : ℝ) := by
        rw [← hk]
        push_cast
        linarith
      have b : (((j : ℤ) - 2 : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
        rw [← hk]
        push_cast
        linarith
      have a' : (0 : ℤ) < (j : ℤ) - 2 := by exact_mod_cast a
      have b' : (j : ℤ) - 2 < 1 := by exact_mod_cast b
      omega

/-- The density in the parts of the program. -/
theorem dens_near (h0 : 0 < n) (h1 : n < 1) {t : ℝ} (ht : 0 ≤ t) :
    cFiveDensity n t = vF n t - vO n * Real.cos (2 * (Real.pi * n)) * vH n t := by
  have c := cos_three (Real.pi * n)
  have hg : gg n t = Kg n - gam n t := rfl
  rw [five_form h0 h1 ht]
  unfold vF vW vP1 vC vP2 vO vH vP1
  rw [hg]
  linear_combination (-8 * Kg n * intB n * (up t * gam n t)) * c

noncomputable def f2 (n t : ℝ) : ℝ := vP2 n * (ex t * av n t * av n t)
noncomputable def f4 (n t : ℝ) : ℝ := vP1 n * (2 * (ex t * av n t * lead n t) +
  -1 * (ex t * av n t * av n t * (av n t * Bg n t)))
noncomputable def f5 (n t : ℝ) : ℝ := vP1 n * (ex t * av n t * av n t * mid n t)

theorem dens_far (h0 : 0 < n) (h1 : n < 1) {t : ℝ} (ht : 0 ≤ t) :
    cFiveDensity n t = f2 n t + (f4 n t + f5 n t) + -1 * tl n t := by
  rw [five_eq h0 h1 ht]
  unfold FHTZeros.five f2 f4 f5 vP2 vP1
  ring

theorem cV3_is (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) (hR : 0 < p.R)
    (hF : Free [2, 3, 4, 5] n) (h : FiveIs n v f) (c : CellC) (hq : c.pole = false ∨ c.q = 0)
    (g : (cV3 f p c).g = true) (gH : (cH f).g = true) :
    ∃ V, Fp (5 * (n + 1)) (fun s => if s ≤ 1 then ht n 1 (vH n) s else 0) V ∧
      (cV3 f p c).Is v (Real.cos (2 * (Real.pi * n)) * (pf c.pole v * V)) := by
  obtain ⟨V, co, a, b, w, d⟩ := Nm.Is.value h0 hv hp hR (cH_is h0 hv h) (ht_cont (vH_cont h0) n 1)
    (fun j i q => q.2) 2 5 (Q := 5 * (n + 1)) (by push_cast; ring) (by unfold jJ; push_cast; linarith)
    (fun j i => by exact_mod_cast no_word h0 h1 hF j i) gH
  refine ⟨V, a, ?_⟩
  have hc2 : f.c2.Is v (Real.cos (2 * (Real.pi * n))) := Sc.Is.congr h.c2 (by rw [pow_zero, div_one])
  have m0 : ∀ j, co j 0 = 0 := fun j => by
    by_contra z
    exact absurd (b j 0 z).1 (by norm_num)
  have m1 : co 0 1 = 0 := by
    by_contra z
    exact absurd (b 0 1 z).2 (by norm_num)
  have sk : skipped n 2 5 (fun j m => Nat.beq m 0 || (Nat.beq m 1 && (Nat.beq j c.q))) co =
      if c.q < jJ then co c.q 1 / ((((c.q : ℕ) : ℤ) - 2 : ℤ) + (((1 : ℕ) : ℤ) - 5 : ℤ) * n) else 0 := by
    unfold skipped
    have inner : ∀ j ∈ Finset.range jJ, (∑ i ∈ Finset.range (j + 1),
        if (Nat.beq i 0 || (Nat.beq i 1 && (Nat.beq j c.q))) = true then
          co j i / ((((j : ℕ) : ℤ) - 2 : ℤ) + (((i : ℕ) : ℤ) - 5 : ℤ) * n) else 0) =
        if j = c.q then co c.q 1 / ((((c.q : ℕ) : ℤ) - 2 : ℤ) + (((1 : ℕ) : ℤ) - 5 : ℤ) * n) else 0 := by
      intro j _
      rw [Finset.sum_eq_single 1]
      · by_cases e : j = c.q
        · simp [e]
        · simp [e]
      · intro i _ i1
        by_cases i0 : i = 0
        · rw [i0, m0]
          simp
        · simp [i0, i1]
      · intro z
        have : j = 0 := by simpa using z
        rw [this, m1]
        simp
    rw [Finset.sum_congr rfl inner, Finset.sum_ite_eq']
    simp
  have v2 := (hc2.mul hv (d c.pole (fun j m => Nat.beq m 0 || (Nat.beq m 1 && (Nat.beq j c.q)))))
  by_cases q0 : c.q = 0
  · have e : cV3 f p c = f.c2.mul ((cH f).val p c.pole (fun j m => Nat.beq m 0 || (Nat.beq m 1 && (Nat.beq j c.q))) 2 5) := by
      unfold cV3
      simp [q0]
    rw [e]
    refine v2.congr ?_
    rw [sk, q0, m1]
    simp
  · have p1 : c.pole = false := hq.resolve_right q0
    have e : cV3 f p c = (f.c2.mul ((cH f).val p c.pole (fun j m => Nat.beq m 0 || (Nat.beq m 1 && (Nat.beq j c.q))) 2 5)).add
        ((p.quart c.q).mul ⟨row1 (word (cH f).rs c.q 1).1 (word (cH f).rs c.q 1).2, true⟩) := by
      unfold cV3
      simp [q0]
    rw [e] at g ⊢
    have gq : (p.quart c.q).g = true := (Sc.mul_g (Sc.add_g g).2).1
    have q35 : c.q = 3 ∨ c.q = 5 := by
      simpa using (Bool.and_eq_true_iff.1 (show (_ && (Nat.beq c.q 3 || Nat.beq c.q 5)) = true from gq)).2
    have qJ : c.q < jJ := by
      unfold jJ
      omega
    have x0 : (c.q : ℝ) - 2 - 4 * n ≠ 0 := fun z => hF 4 (by simp) ((c.q : ℤ) - 2) (by push_cast; linarith)
    refine (v2.add hv ((quart_is hv hp c.q x0).mul hv (w c.q 1))).congr ?_
    rw [sk, ite_eq_left qJ, p1]
    show Real.cos (2 * (Real.pi * n)) * (1 * (V - co c.q 1 / (((c.q : ℤ) - 2 : ℤ) + (((1 : ℕ) : ℤ) - 5 : ℤ) * n))) + _ =
      Real.cos (2 * (Real.pi * n)) * (1 * V)
    rw [show ((((c.q : ℕ) : ℤ) - 2 : ℤ) : ℝ) + ((((1 : ℕ) : ℤ) - 5 : ℤ) : ℝ) * n = (c.q : ℝ) - 2 - 4 * n by
      push_cast
      ring]
    ring

theorem cFar_is (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) (h : FiveIs n v f) (c : CellC)
    (g5 : (cFar f p c).g = true) : ∃ U, Fp (5 * (n + 1)) (fun s => if s ≤ 1 then 0 else
      ht n 5 (cFiveDensity n) s) U ∧ (cFar f p c).Is v U := by
  obtain ⟨g6, g7⟩ := Sc.add_g g5
  obtain ⟨g8, g9⟩ := Sc.add_g g6
  obtain ⟨g10, g11⟩ := Sc.add_g g9
  have g12 := Sc.sm_g g7
  have ca := (av_po h0 h1).1
  have cb := (b_po h0 h1).1
  have cl := (lead_po h0 h1).1
  have cm := (mid_po h0 h1).1
  have ce := ex_cont
  have Ea : FI n v n 1 (f.E.mul f.a) fun t => ex t * av n t := (FI.mul hv h.E h.a).pw (zero_add n)
  have Eaa : FI n v (2 * n) 2 ((f.E.mul f.a).mul f.a) fun t => ex t * av n t * av n t :=
    (FI.mul hv Ea h.a).pw (by ring)
  have G2 : FI n v (2 * n) (3 + 2) _ (f2 n) := FI.sc hv (cP2_is hv h) Eaa
  have a4 : FI n v (4 * n) 4 _ fun t => ex t * av n t * lead n t := (FI.mul hv Ea h.lead).pw (by ring)
  have b4 : FI n v (4 * n) 4 _ fun t => ex t * av n t * av n t * (av n t * Bg n t) :=
    (FI.mul hv Eaa h.ab).pw (by ring)
  have G4 : FI n v (4 * n) (1 + 4) _ (f4 n) :=
    (FI.sc hv (cP1_is hv h) (FI.add hv (FI.sm hv 2 a4) (FI.sm hv (-1) b4))).congr fun t _ => by
      unfold f4
      push_cast
      ring
  have a5 : FI n v (4 * n + 1) 4 _ fun t => ex t * av n t * av n t * mid n t :=
    (FI.mul hv Eaa h.mid).pw (by ring)
  have G5 : FI n v (4 * n + 1) (1 + 4) _ (f5 n) := FI.sc hv (cP1_is hv h) a5
  have c2 : Continuous (f2 n) := by
    unfold f2
    fun_prop
  have c4 : Continuous (f4 n) := by
    unfold f4
    fun_prop
  have c5 : Continuous (f5 n) := by
    unfold f5
    fun_prop
  obtain ⟨i2, j2⟩ := FI.int (Q := 5 * (n + 1)) h0 hv hp G2 c2 (by push_cast; ring) g8
  obtain ⟨i4, j4⟩ := FI.int (Q := 5 * (n + 1)) h0 hv hp G4 c4 (by push_cast; ring) g10
  obtain ⟨i5, j5⟩ := FI.int (Q := 5 * (n + 1)) h0 hv hp G5 c5 (by push_cast; ring) g11
  obtain ⟨i0, j0⟩ := FI.int (Q := 5 * (n + 1)) h0 hv hp h.tl (tl_po h0 h1).1 (by push_cast; ring) g12
  refine ⟨_, ((j2.add (j4.add j5)).add (j0.smul (-1))).congr fun s s0 => ?_,
    ((i2.add hv (i4.add hv i5)).add hv (i0.sm hv (-1))).congr (by push_cast; rfl)⟩
  by_cases s1 : s ≤ 1
  · simp [s1]
  · simp only [s1, ite_false]
    unfold ht
    rw [dens_far h0 h1 (by linarith)]
    ring

theorem cNear_is (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) (hR : 0 < p.R)
    (hF : Free [2, 3, 4, 5] n) (h : FiveIs n v f) (c : CellC) (hq : c.pole = false ∨ c.q = 0)
    (gF : (cF f).g = true) (gV : (cV3 f p c).g = true) (gH : (cH f).g = true) :
    ∃ U, Fp (5 * (n + 1)) (fun s => if s ≤ 1 then ht n 5 (cFiveDensity n) s else 0) U ∧
      (((cF f).val p c.pole (fun _ m => Nat.beq m 1) 2 5).add (((cO f).mul (cV3 f p c)).sm (-1))).Is v
        (pf c.pole v * U) := by
  obtain ⟨V, co, a, b, -, d⟩ := Nm.Is.value h0 hv hp hR (cF_is h0 hv h) (ht_cont (vF_cont h0 h1) n 5)
    (fun j i q => q.2) 2 5 (Q := 5 * (n + 1)) (by push_cast; ring) (by unfold jJ; push_cast; linarith)
    (fun j i => by exact_mod_cast no_word h0 h1 hF j i) gF
  have sk : skipped n 2 5 (fun _ m => Nat.beq m 1) co = 0 := by
    unfold skipped
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
    by_cases i1 : i = 1
    · have : co j i = 0 := by
        by_contra z
        exact (b j i z).1 i1
      simp [this]
    · simp [i1]
  have v1 := d c.pole fun _ m => Nat.beq m 1
  rw [sk, sub_zero] at v1
  obtain ⟨W, a', w'⟩ := cV3_is h0 h1 hv hp hR hF h c hq gV gH
  refine ⟨_, (a.add (a'.smul (-(vO n / mu4 n ^ 4) * Real.cos (2 * (Real.pi * n))))).congr fun s s0 => ?_,
    (v1.add hv ((Sc.Is.mul hv (cO_is hv h) w').sm hv (-1))).congr (by push_cast; ring)⟩
  by_cases s1 : s ≤ 1
  · simp only [s1, ite_true]
    unfold ht
    rw [dens_near h0 h1 (by linarith)]
    have := (mu4_pos n).ne'
    field_simp
    ring
  · simp [s1]

theorem cH_g {p : Pl} {c : CellC} (gV : (cV3 f p c).g = true) : (cH f).g = true := by
  unfold cV3 at gV
  by_cases q0 : c.q = 0
  · simp only [q0, Nat.beq_refl, ite_true] at gV
    exact Nm.val_g (Sc.mul_g gV).2
  · have e : Nat.beq c.q 0 = false := by
      obtain ⟨m, e⟩ := Nat.exists_eq_succ_of_ne_zero q0
      rw [e]
      rfl
    simp only [e] at gV
    exact Nm.val_g (Sc.mul_g (Sc.add_g gV).1).2

theorem five_value (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) (hR : 0 < p.R)
    (hF : Free [2, 3, 4, 5] n) (h : FiveIs n v f) (c : CellC) (hq : c.pole = false ∨ c.q = 0)
    (g : (cFiveV f p c).g = true) :
    (cFiveV f p c).Is v (pf c.pole v * ((5 / 4 : ℝ) ^ (5 * (n + 1) - 3) / mu4 n ^ 5 * cFive n)) := by
  obtain ⟨g1, g2⟩ := Sc.add_g g
  obtain ⟨g3, g4⟩ := Sc.add_g g1
  have gV := (Sc.mul_g (Sc.sm_g g4)).2
  obtain ⟨V, a, a'⟩ := cNear_is h0 h1 hv hp hR hF h c hq (Nm.val_g g3) gV (cH_g gV)
  obtain ⟨W, b, b'⟩ := cFar_is h0 h1 hv hp h c (Sc.nu_g g2)
  have sc := (Fp.scale (T := 5 / 4) (by norm_num) (cFive_spec h0 h1 fun q hq' => hF q (by
    simp only [List.mem_cons, List.not_mem_nil] at hq' ⊢
    tauto))).smul (1 / mu4 n ^ 5)
  have eq := ((a.add b).congr (g := fun s => 1 / mu4 n ^ 5 * cFiveDensity n (5 / 4 * s)) fun s s0 => by
    unfold ht
    by_cases s1 : s ≤ 1
    · simp only [s1, ite_true]
      ring
    · simp only [s1, ite_false]
      ring).unique sc
  refine (a'.add hv (b'.nu hv c.pole)).congr ?_
  rw [show (5 / 4 : ℝ) ^ (5 * (n + 1) - 3) / mu4 n ^ 5 * cFive n =
    1 / mu4 n ^ 5 * ((5 / 4 : ℝ) ^ (5 * (n + 1) - 3) * cFive n) by ring, ← eq]
  unfold pf
  split_ifs <;> ring

theorem five_ne (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) (c : CellA) (E : List V4) (hp : c.p.At n v)
    (hR : 0 < c.p.R) (hF : Free [2, 3, 4, 5] n) (d : CellC) (hq : d.pole = false ∨ d.q = 0)
    (g : (cFiveV (five c E) c.p d).ne = true) : cFive n ≠ 0 := by
  have g' : (cFiveV (five c E) c.p d).g = true := (Bool.and_eq_true_iff.1 g).1
  have := (five_value h0 h1 hv hp hR hF (five_is h0 h1 hv c E hp hR) d hq g').ne hv g
  intro z
  rw [z] at this
  simp at this

/-- One cell: C₅ ≠ 0 for |R n − N₀| ≤ W. -/
theorem cell_ne (c : CellA) (E : List V4) (d : CellC) (hR : 0 < c.p.R) (hW : 0 < c.p.W)
    (hq : d.pole = false ∨ d.q = 0) (g : (cFiveV (five c E) c.p d).ne = true) (h0 : 0 < n) (h1 : n < 1)
    (hF : Free [2, 3, 4, 5] n) (lo : ((c.p.N0 - c.p.W : ℤ) : ℝ) ≤ c.p.R * n)
    (hi : c.p.R * n ≤ ((c.p.N0 + c.p.W : ℤ) : ℝ)) : cFive n ≠ 0 := by
  have W0 : (0 : ℝ) < c.p.W := by exact_mod_cast hW
  push_cast at lo hi
  refine five_ne (v := (c.p.R * n - c.p.N0) / c.p.W) h0 h1 ?_ c E ?_ hR hF d hq g
  · rw [abs_div, abs_of_pos W0, div_le_one W0, abs_le]
    constructor <;> linarith
  · show (c.p.R : ℝ) * n = c.p.N0 + c.p.W * _
    field_simp
    ring

end FHTZeros.TM
