import FHTZeros.SevenChain

/-!
# The value of C₇

`seven_value`: the number of the program is the finite part of the integrand of C₇ in the scaled units.
-/

namespace FHTZeros.TM
open Polynomial Set MeasureTheory Filter Topology FHTNum
set_option linter.unusedVariables false

variable {n v : ℝ}

/-! ### cos aπn / (j − 4 − 2a n) -/

theorem quar_g {p : Pl} {a j : ℕ} (g : (p.quar a j).g = true) : (0 < p.R ∧
    2 * ((2 * a * p.N0 - ((j : ℤ) - 4) * p.R).natAbs + 2 * a * p.W.natAbs) ≤ p.R) ∧ j % 2 = 1 := by
  have : (Nat.blt 0 p.R && Nat.ble (2 * ((2 * a * p.N0 - ((j : ℤ) - 4) * p.R).natAbs + 2 * a * p.W.natAbs)) p.R &&
      Nat.beq (j % 2) 1) = true := g
  simpa [Nat.blt_eq, Nat.ble_eq] using this

/-- cos aπn / (j − 4 − 2a n) for odd j. -/
theorem quar_is {p : Pl} {n v : ℝ} (hv : |v| ≤ 1) (hp : p.At n v) (a j : ℕ) (x0 : (j : ℝ) - 4 - 2 * a * n ≠ 0) :
    (p.quar a j).Is v (Real.cos (a * (Real.pi * n)) / ((j : ℝ) - 4 - 2 * a * n)) := fun g => by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (j : ℝ) - 4 - 2 * a * n := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = (2 * a * p.N0 - ((j : ℤ) - 4) * p.R).natAbs + 2 * a * p.W.natAbs := ⟨_, rfl⟩
  obtain ⟨⟨hR, dR⟩, hj⟩ := quar_g g
  rw [← hd] at dR
  have R0 : (0 : ℝ) < p.R := by exact_mod_cast hR
  have ex : (p.R : ℝ) * |x| ≤ d := by
    have e : (p.R : ℝ) * x = -(((2 * a * p.N0 - ((j : ℤ) - 4) * p.R : ℤ) : ℝ) + 2 * a * p.W * v) := by
      have : (p.R : ℝ) * n = p.N0 + p.W * v := hp
      rw [hx]
      push_cast
      linear_combination (-2 * (a : ℝ)) * this
    rw [show (p.R : ℝ) * |x| = |(p.R : ℝ) * x| by rw [abs_mul, abs_of_pos R0], e, abs_neg, hd, Nat.cast_add, Nat.cast_mul, Nat.cast_natAbs,
      Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    have a0 : (0 : ℝ) ≤ 2 * a := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg a0]
    push_cast
    exact mul_le_of_le_one_right (by positivity) hv
  have x1 : |x| ≤ 1 / 2 := by
    have : (2 : ℝ) * d ≤ p.R := by exact_mod_cast dR
    by_contra c
    push Not at c
    nlinarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤ, σ = if j % 4 == 1 then 1 else -1 := ⟨_, rfl⟩
  have main : |Real.cos (a * (Real.pi * n)) / x - (σ : ℝ) * (Real.pi / 2)| ≤ x ^ 2 := by
    have s := sinc_ne (hx ▸ x0) x1
    have hj4 : j % 4 = 1 ∨ j % 4 = 3 := by omega
    have dv := Nat.div_add_mod j 4
    generalize j / 4 = k at dv
    rcases hj4 with hj4 | hj4
    · have : Real.cos (a * (Real.pi * n)) = Real.sin (Real.pi * x / 2) := by
        rw [← Real.cos_pi_div_two_sub, ← Real.cos_add_int_mul_two_pi (Real.pi / 2 - Real.pi * x / 2) ((k : ℤ) - 1), hx]
        congr 1
        rw [← dv, hj4]
        push_cast
        ring
      rw [this, hσ, hj4]
      norm_num
      exact s
    · have : Real.cos (a * (Real.pi * n)) = -Real.sin (Real.pi * x / 2) := by
        rw [← Real.cos_add_pi_div_two, ← Real.cos_neg (Real.pi * x / 2 + Real.pi / 2),
          ← Real.cos_add_int_mul_two_pi (-(Real.pi * x / 2 + Real.pi / 2)) (k : ℤ), hx]
        congr 1
        rw [← dv, hj4]
        push_cast
        ring
      rw [this, hσ, hj4, neg_div]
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
  have e : ev4 v ⟨σ * (piN * dD / 200000000000000000000), 0, 0, 0⟩ = (σ : ℝ) * m := by
    rw [hm]
    simp [ev4]
  have s1 : |(σ : ℝ)| = 1 := by
    rw [hσ]
    split_ifs <;> norm_num
  rw [← hd, ← hσ, show (dD * d * d / (p.R * p.R) + 3 : ℕ) = dD * d * d / (p.R * p.R) + 1 + 2 by ring, Nat.cast_add _ 2]
  show |(dD : ℝ) * (Real.cos (a * (Real.pi * n)) / x) - ev4 v ⟨σ * (piN * dD / 200000000000000000000), 0, 0, 0⟩| ≤ _
  rw [e, show (dD : ℝ) * (Real.cos (a * (Real.pi * n)) / x) - (σ : ℝ) * m =
    dD * (Real.cos (a * (Real.pi * n)) / x - (σ : ℝ) * (Real.pi / 2)) +
    (σ : ℝ) * (dD * (Real.pi / 2) - m) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos d0]
    exact (mul_le_mul_of_nonneg_left main d0.le).trans fl
  · rw [abs_mul, s1, one_mul]
    exact_mod_cast pc

attribute [local irreducible] Nm.pr Nm.mul Nm.add Nm.sm Nm.cst Nm.at1 Nm.exp Nm.val Nm.sc Fm.tl Fm.lg Fm.pr Fm.mul
  Fm.add Fm.sm Fm.sc Fm.int Fm.at1 Fm.one Fm.uu Sc.mul Sc.add Sc.sm Sc.dbl Sc.nu Pl.co

/-! ### The numbers in front -/

section
variable {f : Five} {g : Seven} (hv : |v| ≤ 1) (F : FiveIs n v f) (G : SevenIs n v g)
include hv F G

theorem sB_is : SI n v 3 (sB f g) (B7.sb n) :=
  (SI.add hv (SI.sm hv 2 (SI.mu hv F.c3 F.I)) (SI.mu hv G.x4 G.K3)).congr (by
    unfold B7.sb
    push_cast
    ring)
theorem sA_is : SI n v 5 (sA f g) (B7.sa n) := by
  have a : SI n v 5 _ _ := SI.mu hv G.x10 F.I3
  have ik : SI n v 5 _ _ := SI.mu hv F.I G.K2
  have b : SI n v 5 _ _ := SI.mu hv G.x8 ik
  have k5 : SI n v 5 _ _ := SI.mu hv G.K3 G.K2
  have c : SI n v 5 _ _ := SI.mu hv F.c3 k5
  have d : SI n v 5 _ _ := SI.mu hv G.x4 ik
  exact (SI.add hv (SI.add hv (SI.sm hv (-1) a) (SI.sm hv 8 b)) (SI.add hv (SI.sm hv 2 c) (SI.sm hv 4 d))).congr (by
    unfold B7.sa
    push_cast
    ring)
omit G in
theorem sP_is : SI n v 1 (sP f) (B7.sp n) := SI.mu hv F.c1 F.K
theorem sCon_is : SI n v 7 (sCon f g) (B7.scn n) := by
  have a : SI n v 7 _ _ := SI.mu hv (sA_is hv F G) G.K2
  have ik : SI n v 4 _ _ := SI.mu hv F.I F.K
  have b : SI n v 7 _ _ := SI.mu hv (sB_is hv F G) ik
  have ii : SI n v 6 _ _ := SI.mu hv F.I F.I
  have kj : SI n v 6 _ _ := SI.mu hv F.K F.I3
  have c : SI n v 7 _ _ := SI.mu hv (sP_is hv F) (SI.add hv (SI.sm hv 8 ii) (SI.sm hv (-2) kj))
  exact (SI.add hv (SI.add hv (SI.add hv G.I7 a) (SI.sm hv 8 b)) c).congr (by
    unfold B7.scn
    push_cast
    ring)
theorem sO1_is : SI n v 6 (sO1 f g) (B7.o1 n) := by
  have kj : SI n v 6 _ _ := SI.mu hv F.K F.I3
  have a : SI n v 6 _ _ := SI.mu hv G.x4 kj
  have ik : SI n v 6 _ _ := SI.mu hv F.I G.K3
  have b : SI n v 6 _ _ := SI.mu hv F.c1 ik
  have c : SI n v 6 _ _ := SI.mu hv G.K3 G.K3
  have d : SI n v 6 _ _ := SI.mu hv F.I F.I
  exact (SI.add hv (SI.add hv (SI.sm hv 4 a) (SI.sm hv (-32) b)) (SI.add hv (SI.sm hv (-4) c) (SI.sm hv (-16) d))).congr (by
    unfold B7.o1
    push_cast
    ring)
theorem sO3_is : SI n v 4 (sO3 f g) (B7.o3 n) := by
  have ik : SI n v 4 _ _ := SI.mu hv F.I F.K
  have a : SI n v 4 _ _ := SI.mu hv F.c1 ik
  have b : SI n v 4 _ _ := SI.mu hv G.K2 G.K2
  exact (SI.add hv (SI.sm hv 32 a) (SI.sm hv 8 b)).congr (by
    unfold B7.o3
    push_cast
    ring)
theorem sL_is : SI n v 5 (sL f g) (B7.sl n) := by
  have a : SI n v 5 _ _ := SI.mu hv (sB_is hv F G) G.K2
  have ik : SI n v 4 _ _ := SI.mu hv F.I F.K
  have b : SI n v 5 _ _ := SI.mu hv (sP_is hv F) ik
  exact (SI.add hv (SI.sm hv (-4) a) (SI.add hv (SI.sm hv (-16) b) (SI.sm hv 2 F.I3))).congr (by
    unfold B7.sl
    push_cast
    ring)
end

/-! ### Near the bang -/

/-- No word with one or three factors t^n. -/
def Sk7 (j m : ℕ) : Prop := (m ≠ 1 ∧ m ≠ 3) ∧ m ≤ j

theorem EN.sk {w k : ℕ} {x : Nm} {f : ℝ → ℝ} (h : EN n v w k x f) (a : k ≠ 1 ∧ k ≠ 3 := by norm_num) : NI n v w Sk7 x f :=
  h.mono fun j i q => ⟨by rw [q.1]; exact a, q.2⟩

theorem cF7_is (h0 : 0 < n) (hv : |v| ≤ 1) {f : Five} {w : Near7} {g : Seven} (F : FiveIs n v f) (W : Near7Is n v f w)
    (G : SevenIs n v g) : NI n v 7 Sk7 (cF7 f w g) (B7.f7 n) := by
  have scc : ∀ {w k k' : ℕ} {S : ℕ → ℕ → Prop} {x : Nm} {c : Sc} {a : ℝ} {φ : ℝ → ℝ}, SI n v k c a → NI n v w S x φ →
      k + w = k' → NI n v k' S (x.sc c) fun t => a * φ t := fun hc hx e => e ▸ NI.sc h0 hv hc hx
  have gg : EN n v 2 2 _ _ := EN.mul h0 hv W.gam W.gam
  have gl : EN n v 3 3 _ _ := EN.mul h0 hv W.gam W.l2
  have e : EN n v 4 4 _ _ := EN.mul h0 hv W.gam (NI.add hv (NI.sm hv (-8) W.L3) (NI.sm hv 4 gl))
  have r : NI n v 6 Sk7 _ _ := NI.add hv (NI.add hv (scc G.K2 W.R4.sk rfl) (scc F.K W.R5.sk rfl)) W.R6.sk
  have s1 : NI n v 7 Sk7 _ _ := NI.add hv (scc (sA_is hv F G) gg.sk rfl) (scc (sL_is hv F G) W.l2.sk rfl)
  have s2 : NI n v 7 Sk7 _ _ := NI.add hv (scc (sB_is hv F G) e.sk rfl) (scc (sP_is hv F) r rfl)
  have n7' : NI n v 7 Sk7 g.n7 (B7.n7 n) := G.n7.mono fun j i q => ⟨by have := q.1; omega, q.2⟩
  have con : NI n v 7 Sk7 _ fun _ => B7.scn n := Nm.is_cst (S := Sk7) hv (sCon_is hv F G) ⟨by norm_num, le_rfl⟩
  have s3 : NI n v 7 Sk7 _ _ := NI.add hv (NI.add hv (scc (SI.sm hv 2 F.I) W.n4.sk rfl) (NI.sm hv (-1) n7')) con
  refine (N0.mul h0 hv (fun i j m q => ⟨q.1, by have := q.2; omega⟩) W.up (NI.add hv (NI.add hv s1 s2) s3)).congr
    fun t _ => ?_
  unfold B7.f7
  push_cast
  ring

/-- No word meets the exponent of the divergence. -/
theorem no_word7 (h0 : 0 < n) (h1 : n < 1) (hF : Free [2, 3, 4, 5, 6, 7] n) (j i : ℕ) (hij : i ≤ j) :
    ((((j : ℕ) : ℤ) - 4 : ℤ) : ℝ) + ((((i : ℕ) : ℤ) - 7 : ℤ) : ℝ) * n ≠ 0 := by
  have := d_free h0 h1 hF (j := j) (m := i) ⟨Nat.zero_le _, hij⟩
  push_cast
  intro z
  exact this (by linarith)

/-- A function whose words all have m factors t^n, times cos aπn with 2a = 7 − m. -/
theorem cVq_is (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) (hR : 0 < p.R)
    (hF : Free [2, 3, 4, 5, 6, 7] n) {a m q w : ℕ} (ham : 2 * a + m = 7) (m0 : 0 < m) (a1 : 0 < a) {pole : Bool} {x : Sc} {H : Nm}
    {φ : ℝ → ℝ} (hx : x.Is v (Real.cos (a * (Real.pi * n)))) (hH : EN n v w m H φ) (hc : Continuous φ)
    (hq : pole = false ∨ q = 0) (gt : (cVq p pole a m q x H).g = true) :
    ∃ V, Fp (7 * (n + 1)) (fun s => if s ≤ 1 then ht n w φ s else 0) V ∧
      (cVq p pole a m q x H).Is v (Real.cos (a * (Real.pi * n)) * (pf pole v * V)) := by
  have gH : H.g = true := by
    unfold cVq at gt
    by_cases q0 : q = 0
    · simp only [q0, Nat.beq_refl, ite_true] at gt
      exact Nm.val_g (Sc.mul_g gt).2
    · have e : Nat.beq q 0 = false := by
        obtain ⟨m, e⟩ := Nat.exists_eq_succ_of_ne_zero q0
        rw [e]
        rfl
      simp only [e] at gt
      exact Nm.val_g (Sc.mul_g (Sc.add_g gt).1).2
  obtain ⟨V, co, a', b, w', d⟩ := Nm.Is.value h0 hv hp hR hH (ht_cont hc n w)
    (fun j i q => q.2) 4 7 (Q := 7 * (n + 1)) (by push_cast; ring) (by unfold jJ; push_cast; linarith)
    (fun j i => by exact_mod_cast no_word7 h0 h1 hF j i) gH
  refine ⟨V, a', ?_⟩
  have other : ∀ j i, i ≠ m → co j i = 0 := fun j i im => by
    by_contra z
    exact im (b j i z).1
  have small : ∀ j, j < m → co j m = 0 := fun j jm => by
    by_contra z
    have := (b j m z).2
    omega
  have sk : skipped n 4 7 (fun j i => !(Nat.beq i m) || Nat.beq j q) co =
      if q < jJ then co q m / ((((q : ℕ) : ℤ) - 4 : ℤ) + (((m : ℕ) : ℤ) - 7 : ℤ) * n) else 0 := by
    unfold skipped
    have inner : ∀ j ∈ Finset.range jJ, (∑ i ∈ Finset.range (j + 1),
        if (!(Nat.beq i m) || Nat.beq j q) = true then
          co j i / ((((j : ℕ) : ℤ) - 4 : ℤ) + (((i : ℕ) : ℤ) - 7 : ℤ) * n) else 0) =
        if j = q then co q m / ((((q : ℕ) : ℤ) - 4 : ℤ) + (((m : ℕ) : ℤ) - 7 : ℤ) * n) else 0 := by
      intro j _
      rw [Finset.sum_eq_single m]
      · by_cases e : j = q
        · simp [e]
        · simp [e]
      · intro i _ im
        rw [other j i im]
        simp
      · intro z
        rw [small j (by simpa using z)]
        simp
    rw [Finset.sum_congr rfl inner, Finset.sum_ite_eq']
    simp
  have v2 := (hx.mul hv (d pole (fun j i => !(Nat.beq i m) || Nat.beq j q)))
  by_cases q0 : q = 0
  · have e : cVq p pole a m q x H = x.mul (H.val p pole (fun j i => !(Nat.beq i m) || Nat.beq j q) 4 7) := by
      unfold cVq
      simp [q0]
    rw [e]
    refine v2.congr ?_
    rw [sk, q0, small 0 m0]
    simp
  · have p1 : pole = false := hq.resolve_right q0
    have e : cVq p pole a m q x H = (x.mul (H.val p pole (fun j i => !(Nat.beq i m) || Nat.beq j q) 4 7)).add
        ((p.quar a q).mul ⟨row1 (word H.rs q m).1 (word H.rs q m).2, true⟩) := by
      unfold cVq
      simp [q0]
    rw [e] at gt ⊢
    have gq : (p.quar a q).g = true := (Sc.mul_g (Sc.add_g gt).2).1
    have ma : (((m : ℕ) : ℤ) - 7 : ℤ) = -(2 * (a : ℤ)) := by omega
    have x0 : (q : ℝ) - 4 - 2 * a * n ≠ 0 := fun z => by
      refine hF (2 * a) (by
        have : a = 1 ∨ a = 2 ∨ a = 3 := by omega
        rcases this with e | e | e <;> rw [e] <;> decide) ((q : ℤ) - 4) ?_
      push_cast
      linarith
    have hqr := (quar_is hv hp a q x0)
    have qJ : q < jJ := by
      have g2 := quar_g gq
      obtain ⟨⟨R0, dR⟩, -⟩ := g2
      have R1 : (0 : ℝ) < p.R := by exact_mod_cast R0
      have hp' : (p.R : ℝ) * n = p.N0 + p.W * v := hp
      have dR' : (2 : ℤ) * (|2 * (a : ℤ) * p.N0 - ((q : ℤ) - 4) * p.R| + 2 * a * |p.W|) ≤ p.R := by
        have := (Int.ofNat_le.2 dR)
        push_cast at this
        simpa using this
      have dR2 : (2 : ℝ) * (|2 * (a : ℝ) * p.N0 - ((q : ℝ) - 4) * p.R| + 2 * a * |(p.W : ℝ)|) ≤ p.R := by
        exact_mod_cast dR'
      have b1 := neg_abs_le (2 * (a : ℝ) * p.N0 - ((q : ℝ) - 4) * p.R)
      have b2 : -|(p.W : ℝ)| ≤ p.W * v := by
        have := neg_abs_le ((p.W : ℝ) * v)
        rw [abs_mul] at this
        have := mul_le_of_le_one_right (abs_nonneg (p.W : ℝ)) hv
        linarith
      have a3 : (a : ℝ) ≤ 3 := by
        have : a ≤ 3 := by omega
        exact_mod_cast this
      have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      have b3 := mul_le_mul_of_nonneg_left b2 a0
      have b4 : (a : ℝ) * (p.R * n) ≤ 3 * p.R := by
        have : (p.R : ℝ) * n ≤ p.R := mul_le_of_le_one_right R1.le h1.le
        exact mul_le_mul a3 this (by positivity) (by norm_num)
      rw [hp'] at b4
      have b5 : ((q : ℝ) - 4) * p.R ≤ 7 * p.R := by linarith
      have b6 : (q : ℝ) - 4 ≤ 7 := le_of_mul_le_mul_right b5 R1
      have b7 : (q : ℝ) ≤ ((11 : ℕ) : ℝ) := by
        push_cast
        linarith
      have b8 : q ≤ 11 := by exact_mod_cast b7
      unfold jJ
      omega
    refine (v2.add hv (hqr.mul hv (w' q m))).congr ?_
    rw [sk, ite_eq_left qJ, p1]
    show Real.cos (a * (Real.pi * n)) * (1 * (V - co q m / (((q : ℤ) - 4 : ℤ) + (((m : ℕ) : ℤ) - 7 : ℤ) * n))) + _ =
      Real.cos (a * (Real.pi * n)) * (1 * V)
    rw [ma, show (((q : ℤ) - 4 : ℤ) : ℝ) + ((-(2 * (a : ℤ)) : ℤ) : ℝ) * n = (q : ℝ) - 4 - 2 * a * n by
      push_cast
      ring]
    ring

theorem f7_cont (h0 : 0 < n) : Continuous (B7.f7 n) := by
  obtain ⟨X, L3, l3, q3, q4, n4, n5, r4, r5, h4, M4, cK, n7⟩ := B7.cont7 h0
  have g := gam_cont h0
  have d := del_cont h0
  have m := muu_cont h0
  have u := up_cont
  unfold B7.f7 B7.R6 B7.R5 B7.R4 B7.S4 B7.l2
  fun_prop

set_option maxHeartbeats 1000000 in
theorem cNear7_is (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) (hR : 0 < p.R)
    (hF : Free [2, 3, 4, 5, 6, 7] n) {f : Five} {w : Near7} {g : Seven} (F : FiveIs n v f) (W : Near7Is n v f w)
    (G : SevenIs n v g) {pole : Bool} {a1 a3 : ℕ} (hq1 : pole = false ∨ a1 = 0) (hq3 : pole = false ∨ a3 = 0)
    (gF : (cF7 f w g).g = true) (g1 : (cVq p pole 3 1 a1 f.c3' (f.up.mul f.gam)).g = true)
    (g3 : (cVq p pole 2 3 a3 g.x4 (f.up.mul w.L3)).g = true) :
    ∃ U, Fp (7 * (n + 1)) (fun s => if s ≤ 1 then ht n 7 (cSevenDensity n) s else 0) U ∧
      (((cF7 f w g).val p pole (fun _ m => Nat.beq m 1 || Nat.beq m 3) 4 7).add
        (((sO1 f g).mul (cVq p pole 3 1 a1 f.c3' (f.up.mul f.gam))).add
          ((sO3 f g).mul (cVq p pole 2 3 a3 g.x4 (f.up.mul w.L3))))).Is v (pf pole v * U) := by
  obtain ⟨V, co, a, b, -, d⟩ := Nm.Is.value h0 hv hp hR (cF7_is h0 hv F W G) (ht_cont (f7_cont h0) n 7)
    (fun j i q => q.2) 4 7 (Q := 7 * (n + 1)) (by push_cast; ring) (by unfold jJ; push_cast; linarith)
    (fun j i => by exact_mod_cast no_word7 h0 h1 hF j i) gF
  have sk : skipped n 4 7 (fun _ m => Nat.beq m 1 || Nat.beq m 3) co = 0 := by
    unfold skipped
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
    by_cases i1 : i = 1 ∨ i = 3
    · have : co j i = 0 := by
        by_contra z
        have := (b j i z).1
        omega
      simp [this]
    · have : (Nat.beq i 1 || Nat.beq i 3) = false := by
        rw [Bool.or_eq_false_iff]
        exact ⟨Bool.eq_false_iff.2 fun h => i1 (Or.inl (Nat.eq_of_beq_eq_true h)),
          Bool.eq_false_iff.2 fun h => i1 (Or.inr (Nat.eq_of_beq_eq_true h))⟩
      simp [this]
  have v1 := d pole fun _ m => Nat.beq m 1 || Nat.beq m 3
  rw [sk, sub_zero] at v1
  have unz : ∀ {s : Sc} {a : ℝ}, SI n v 0 s a → s.Is v a := fun h => Sc.Is.congr h (by rw [pow_zero, div_one])
  obtain ⟨V1, a1', w1⟩ := cVq_is h0 h1 hv hp hR hF (a := 3) (m := 1) (w := 1) (by norm_num) (by norm_num) (by norm_num)
    (unz F.c3) (N0.mul h0 hv (Em.up 1) W.up W.gam) (up_cont.mul (gam_cont h0)) hq1 g1
  obtain ⟨V3, a3', w3⟩ := cVq_is h0 h1 hv hp hR hF (a := 2) (m := 3) (w := 3) (by norm_num) (by norm_num) (by norm_num)
    (unz G.x4) (N0.mul h0 hv (Em.up 3) W.up W.L3) (up_cont.mul (B7.cont7 h0).L3) hq3 g3
  have m0 := (mu4_pos n).ne'
  refine ⟨_, ((a.add (a1'.smul (B7.o1 n / mu4 n ^ 6 * Real.cos ((3 : ℕ) * (Real.pi * n))))).add
    (a3'.smul (B7.o3 n / mu4 n ^ 4 * Real.cos ((2 : ℕ) * (Real.pi * n))))).congr fun s s0 => ?_,
    (v1.add hv ((Sc.Is.mul hv (sO1_is hv F G) w1).add hv (Sc.Is.mul hv (sO3_is hv F G) w3))).congr (by ring)⟩
  by_cases s1 : s ≤ 1
  · simp only [s1, ite_true]
    unfold ht
    rw [B7.seven_form h0 h1 (by linarith)]
    push_cast
    field_simp
    ring
  · simp [s1]

/-! ### Far out -/

noncomputable def e1 (n t : ℝ) : ℝ := B7.sa n * (ex t * (av n t * av n t))
noncomputable def e2 (n t : ℝ) : ℝ := ((4 : ℤ) : ℝ) * B7.sb n * (ex t * (av n t * (2 * lead n t +
  -1 * (av n t * (av n t * Bg n t)) + av n t * FHTNum.mid n t)))
noncomputable def e3 (n t : ℝ) : ℝ := B7.sp n * yy n t

theorem seven_far (h0 : 0 < n) (h1 : n < 1) {t : ℝ} (ht : 0 ≤ t) :
    cSevenDensity n t = e1 n t + e2 n t + (e3 n t + ts n t) := by
  rw [seven_phases h0 h1 ht]
  unfold e1 e2 e3 B7.sa B7.sb B7.sp xx
  push_cast
  ring

theorem cFar7_is (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) {f : Five} {g : Seven}
    (F : FiveIs n v f) (G : SevenIs n v g) (c : CellS) (g5 : (cFar7 f g p c).g = true) :
    ∃ U, Fp (7 * (n + 1)) (fun s => if s ≤ 1 then 0 else ht n 7 (cSevenDensity n) s) U ∧ (cFar7 f g p c).Is v U := by
  obtain ⟨g6, g7⟩ := Sc.add_g g5
  obtain ⟨h_1, h_2⟩ := Sc.add_g g6
  obtain ⟨h_3, h_4⟩ := Sc.add_g g7
  have ca := (av_po h0 h1).1
  have cb := (b_po h0 h1).1
  have cl := (lead_po h0 h1).1
  have cm := (mid_po h0 h1).1
  have ce := ex_cont
  have aa : FI n v (2 * n) 2 _ _ := FI.mu hv F.a F.a (by ring)
  have G1 : FI n v (2 * n) 7 _ (e1 n) := FI.scu hv (sA_is hv F G) (FI.mu hv F.E aa (zero_add _))
  have w : FI n v (3 * n) 3 _ _ := FI.mu hv F.a F.ab (by ring)
  have am : FI n v (3 * n + 1) 3 _ _ := FI.mu hv F.a F.mid (by ring)
  have i2 : FI n v (3 * n + 1) 3 _ _ :=
    FI.add hv (FI.uu hv (FI.add hv (FI.sm hv 2 F.lead) (FI.sm hv (-1) w)) (l' := 3 * n + 1) (by ring)) am
  have j2 : FI n v (4 * n + 1) 4 _ _ := FI.mu hv F.a i2 (by ring)
  have G2 : FI n v (4 * n + 1) 7 _ (e2 n) :=
    (FI.scu hv (SI.sm hv 4 (sB_is hv F G)) (FI.mu hv F.E j2 (zero_add _))).congr fun t _ => by
      unfold e2
      push_cast
      ring
  have z1 : FI n v (6 * n) 6 _ _ :=
    FI.mu hv F.lead (FI.add hv (FI.sm hv 8 F.lead) (FI.sm hv (-24) w)) (by ring)
  have z2 : FI n v (6 * n) 6 _ _ := FI.mu hv w w (by ring)
  have z3 : FI n v (4 * n) 4 _ _ := FI.mu hv F.a F.lagg (by ring)
  have z4 : FI n v (5 * n) 5 _ _ := FI.mu hv F.a z3 (by ring)
  have z5 : FI n v (6 * n) 6 _ _ := FI.mu hv F.a (FI.add hv (FI.sm hv 4 z4) F.tl) (by ring)
  have z : FI n v (6 * n) 6 _ _ := FI.add hv (FI.add hv z1 (FI.sm hv 10 z2)) (FI.sm hv (-2) z5)
  have y : FI n v (6 * n + 1) 6 _ _ :=
    FI.mu hv am (FI.add hv (FI.sm hv 16 F.lead) (FI.sm hv (-8) w)) (by ring)
  have m2 : FI n v (5 * n + 2) 5 _ _ := FI.mu hv F.a G.m2 (by ring)
  have m2' : FI n v (6 * n + 2) 6 _ _ := FI.mu hv F.a m2 (by ring)
  have i3 : FI n v (6 * n + 2) 6 _ _ := FI.add hv
    (FI.uu hv (FI.add hv (FI.uu hv z (l' := 6 * n + 1) (by ring)) y) (l' := 6 * n + 2) (by ring)) (FI.sm hv (-1) m2')
  have G3 : FI n v (6 * n + 2) 7 _ (e3 n) :=
    (FI.scu hv (sP_is hv F) (FI.mu hv F.E i3 (zero_add _))).congr fun t _ => by
      unfold e3 yy
      push_cast
      ring
  have c1 : Continuous (e1 n) := by
    unfold e1
    fun_prop
  have c2 : Continuous (e2 n) := by
    unfold e2
    fun_prop
  have c3 : Continuous (e3 n) := continuous_const.mul (yy_po h0 h1).1
  obtain ⟨i1, k1⟩ := FI.int (Q := 7 * (n + 1)) h0 hv hp G1 c1 (by push_cast; ring) h_1
  obtain ⟨i2, k2⟩ := FI.int (Q := 7 * (n + 1)) h0 hv hp G2 c2 (by push_cast; ring) h_2
  obtain ⟨i3, k3⟩ := FI.int (Q := 7 * (n + 1)) h0 hv hp G3 c3 (by push_cast; ring) h_3
  obtain ⟨i4, k4⟩ := FI.int (Q := 7 * (n + 1)) h0 hv hp G.t7 (ts_po h0 h1).1 (by push_cast; ring) h_4
  refine ⟨_, ((k1.add k2).add (k3.add k4)).congr fun s s0 => ?_, (i1.add hv i2).add hv (i3.add hv i4)⟩
  by_cases s1 : s ≤ 1
  · simp [s1]
  · simp only [s1, ite_false]
    unfold ht
    rw [seven_far h0 h1 (by linarith)]
    ring

/-! ### The value -/

/-- If the number of the program is not zero, then the finite part of the integrand of C₇ is not zero. -/
theorem seven_audible (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) (c : CellA) (E : List V4) (hp : c.p.At n v)
    (hR : 0 < c.p.R) (hF : Free [2, 3, 4, 5, 6, 7] n) (d : CellS) (hq : d.pole = false ∨ d.q1 = 0 ∧ d.q3 = 0)
    (gt : (cSevenV (five c E) c.p d).ne = true) : Audible (7 * (n + 1)) (cSevenDensity n) := by
  have F := five_is h0 h1 hv c E hp hR
  have W := near7_is h0 hv c E hp
  have G := seven_is h0 h1 hv c E hp hR d
  have g0 : (cSevenV (five c E) c.p d).g = true := (Bool.and_eq_true_iff.1 gt).1
  generalize hf : five c E = f at F W G gt g0
  obtain ⟨g1, g2⟩ := Sc.add_g g0
  obtain ⟨g3, g4⟩ := Sc.add_g g1
  obtain ⟨g5, g6⟩ := Sc.add_g g4
  obtain ⟨U, a, a'⟩ := cNear7_is h0 h1 hv hp hR hF F W G (hq.imp id And.left) (hq.imp id And.right)
    (Nm.val_g g3) (Sc.mul_g g5).2 (Sc.mul_g g6).2
  obtain ⟨T, b, b'⟩ := cFar7_is h0 h1 hv hp F G d (Sc.nu_g g2)
  have m0 := mu4_pos n
  have all := (a.add b).congr (g := fun s => 1 / mu4 n ^ 7 * cSevenDensity n (5 / 4 * s)) fun s s0 => by
    unfold ht
    by_cases s1 : s ≤ 1
    · simp only [s1, ite_true]
      ring
    · simp only [s1, ite_false]
      ring
  have val : (cSevenV f c.p d).Is v (pf d.pole v * (U + T)) := (a'.add hv (b'.nu hv d.pole)).congr (by
    unfold pf
    split_ifs <;> ring)
  have nz : U + T ≠ 0 := fun z => by
    have := val.ne hv gt
    rw [z] at this
    simp at this
  have back := ((Fp.scale (T := 4 / 5) (by norm_num) all).smul (mu4 n ^ 7)).congr (g := cSevenDensity n)
    fun s s0 => by
      rw [show (5 / 4 : ℝ) * (4 / 5 * s) = s by ring]
      field_simp
  refine (audible_iff back).2 ?_
  have : (0 : ℝ) < (4 / 5) ^ (7 * (n + 1) - 3) := Real.rpow_pos_of_pos (by norm_num) _
  exact mul_ne_zero (pow_pos m0 7).ne' (mul_ne_zero this.ne' nz)

/-- One cell: C₇ ≠ 0 for |R n − N₀| ≤ W. -/
theorem scell_ne (c : CellA) (E : List V4) (d : CellS) (hR : 0 < c.p.R) (hW : 0 < c.p.W)
    (hq : d.pole = false ∨ d.q1 = 0 ∧ d.q3 = 0) (gt : (cSevenV (five c E) c.p d).ne = true) (h0 : 0 < n) (h1 : n < 1)
    (hF : Free [2, 3, 4, 5, 6, 7] n) (lo : ((c.p.N0 - c.p.W : ℤ) : ℝ) ≤ c.p.R * n)
    (hi : c.p.R * n ≤ ((c.p.N0 + c.p.W : ℤ) : ℝ)) : Audible (7 * (n + 1)) (cSevenDensity n) := by
  have W0 : (0 : ℝ) < c.p.W := by exact_mod_cast hW
  push_cast at lo hi
  refine seven_audible (v := (c.p.R * n - c.p.N0) / c.p.W) h0 h1 ?_ c E ?_ hR hF d hq gt
  · rw [abs_div, abs_of_pos W0, div_le_one W0, abs_le]
    constructor <;> linarith
  · show (c.p.R : ℝ) * n = c.p.N0 + c.p.W * _
    field_simp
    ring

end FHTZeros.TM
