import FHTZeros.DChain
import FHTZeros.FiveValue

/-!
# The value of D₅

`dfive_value`: the number of the program is D₅ in the scaled units.
-/

namespace FHTZeros.TM
open Polynomial Set MeasureTheory Filter Topology FHTNum
set_option linter.unusedVariables false

variable {n v : ℝ} {f : Five} {g : DChain}

attribute [local irreducible] Nm.pr Nm.mul Nm.add Nm.sm Nm.cst Nm.at1 Nm.exp Nm.val Nm.sc Fm.tl Fm.lg Fm.pr Fm.mul
  Fm.add Fm.sm Fm.sc Fm.int Fm.at1 Fm.one Sc.mul Sc.add Sc.sm Sc.dbl Sc.nu Pl.co dFiveN

/-! ### Products with a given number of letters -/

theorem NZ.sc (hn : 0 < n) (hv : |v| ≤ 1) {k k' m : ℕ} {x : Nm} {c : Sc} {a : ℝ} {φ : ℝ → ℝ} (hc : SI n v k' c a)
    (hx : NZ n v k x φ) (e : k' + k = m := by rfl) : NZ n v m (x.sc c) fun t => a * φ t := by
  have := NI.sc hn hv hc hx
  rwa [e] at this
theorem SI.mu (hv : |v| ≤ 1) {k k' m : ℕ} {c d : Sc} {a b : ℝ} (h : SI n v k c a) (h' : SI n v k' d b)
    (e : k + k' = m := by rfl) : SI n v m (c.mul d) (a * b) := by
  have := SI.mul hv h h'
  rwa [e] at this
theorem FI.mu (hv : |v| ≤ 1) {k k' m : ℕ} {l l' l'' : ℝ} {x y : Fm} {φ ψ : ℝ → ℝ} (h : FI n v l k x φ)
    (h' : FI n v l' k' y ψ) (e' : l + l' = l'') (e : k + k' = m := by rfl) :
    FI n v l'' m (x.mul y) fun t => φ t * ψ t := by
  have := FI.mul hv h h'
  rwa [e, e'] at this
theorem FI.scu (hv : |v| ≤ 1) {k k' m : ℕ} {l : ℝ} {x : Fm} {c : Sc} {a : ℝ} {φ : ℝ → ℝ} (hc : SI n v k' c a)
    (hx : FI n v l k x φ) (e : k' + k = m := by rfl) : FI n v l m (x.sc c) fun t => a * φ t := by
  have := FI.sc hv hc hx
  rwa [e] at this

/-! ### The numbers in front -/

noncomputable def wA (n : ℝ) : ℝ := 4 * (Real.cos (5 * (Real.pi * n)) * intBv n) +
  2 * ((2 * Real.cos (4 * (Real.pi * n)) + Real.cos (2 * (Real.pi * n))) * (Kg n * Kg n * Kgv n))
noncomputable def wB (n : ℝ) : ℝ := 8 * (Real.cos (3 * (Real.pi * n)) * intB n) +
  4 * (Real.cos (2 * (Real.pi * n)) * (Kg n * (Kg n * Kg n)))
noncomputable def wC (n : ℝ) : ℝ := Real.cos (3 * (Real.pi * n)) * Kgv n
noncomputable def wE (n : ℝ) : ℝ := Real.cos (Real.pi * n) * Kg n

theorem dA_is (hv : |v| ≤ 1) (h : FiveIs n v f) (d : DIs n v g) : SI n v 5 (dA f g) (wA n) := by
  have a : SI n v 5 _ _ := SI.mu hv d.c5 d.I
  have b : SI n v 2 _ _ := SI.mu hv h.K h.K
  have b' : SI n v 5 _ _ := SI.mu hv b d.K
  have c : SI n v 0 _ _ := SI.add hv (SI.sm hv 2 d.c4) h.c2
  have e : SI n v 5 _ _ := SI.mu hv c b'
  exact (SI.add hv (SI.sm hv 4 a) (SI.sm hv 2 e)).congr (by
    unfold wA
    push_cast
    ring)
theorem dB_is (hv : |v| ≤ 1) (h : FiveIs n v f) : SI n v 3 (dB f) (wB n) := by
  have a : SI n v 3 _ _ := SI.mu hv h.c3 h.I
  have b : SI n v 2 _ _ := SI.mu hv h.K h.K
  have b' : SI n v 3 _ _ := SI.mu hv h.K b
  have e : SI n v 3 _ _ := SI.mu hv h.c2 b'
  exact (SI.add hv (SI.sm hv 8 a) (SI.sm hv 4 e)).congr (by
    unfold wB
    push_cast
    ring)
theorem dC_is (hv : |v| ≤ 1) (h : FiveIs n v f) (d : DIs n v g) : SI n v 3 (dC f g) (wC n) := SI.mu hv h.c3 d.K
theorem dE_is (hv : |v| ≤ 1) (h : FiveIs n v f) : SI n v 1 (dE f) (wE n) := SI.mu hv h.c1 h.K

/-! ### Near the bang -/

noncomputable def nX (n t : ℝ) : ℝ := FHTZeros.gg n t * (4 * (FHTZeros.gg n t * (FHTNum.mid n t -
  FHTZeros.gg n t * FHTZeros.del n t)) + 8 * (intB n - FHTZeros.lam n t))
noncomputable def nY (n t : ℝ) : ℝ := ggv n t * (4 * (FHTZeros.gg n t * (2 * FHTNum.mid n t -
    3 * (FHTZeros.gg n t * FHTZeros.del n t))) + 8 * (intB n - FHTZeros.lam n t)) +
  FHTZeros.gg n t * (4 * (FHTZeros.gg n t * (midv n t - FHTZeros.gg n t * delv n t)) + 8 * hhv n t)
noncomputable def nD (n t : ℝ) : ℝ := FHTZeros.up t * (wA n * (FHTZeros.gg n t * FHTZeros.gg n t) +
  wB n * (FHTZeros.gg n t * ggv n t) + (wC n * nX n t + wE n * nY n t) + (nuuv n t - dJ n))

theorem dX_is (h0 : 0 < n) (hv : |v| ≤ 1) (h : FiveIs n v f) (d : DIs n v g) : NZ n v 4 (dX f g) (nX n) := by
  have a := NI.add hv d.mid1 (NI.sm hv (-1) (h.gd.low (Nat.zero_le 1)))
  have b : NZ n v 3 _ _ := NZ.mul h0 hv h.gg a
  have c : NZ n v 4 _ _ := NZ.mul h0 hv h.gg (NI.add hv (NI.sm hv 4 b) (NI.sm hv 8 h.hh))
  refine c.congr fun t _ => ?_
  unfold nX
  push_cast
  ring

theorem dY_is (h0 : 0 < n) (hv : |v| ≤ 1) (h : FiveIs n v f) (d : DIs n v g) : NZ n v 6 (dY f g) (nY n) := by
  have a := NI.add hv (NI.sm hv 2 d.mid1) (NI.sm hv (-3) (h.gd.low (Nat.zero_le 1)))
  have b : NZ n v 3 _ _ := NZ.mul h0 hv h.gg a
  have c : NZ n v 6 _ _ := NZ.mul h0 hv d.gg (NI.add hv (NI.sm hv 4 b) (NI.sm hv 8 h.hh))
  have a1 : NZ n v 4 _ _ := NZ.mul h0 hv h.gg d.del
  have a2 := NI.add hv d.mid2 (NI.sm hv (-1) a1)
  have b2 : NZ n v 5 _ _ := NZ.mul h0 hv h.gg a2
  have c2 : NZ n v 6 _ _ := NZ.mul h0 hv h.gg (NI.add hv (NI.sm hv 4 b2) (NI.sm hv 8 d.hh))
  refine (NI.add hv c c2).congr fun t _ => ?_
  unfold nY
  push_cast
  ring

theorem dNear_is (h0 : 0 < n) (hv : |v| ≤ 1) (h : FiveIs n v f) (d : DIs n v g) : NZ n v 7 (dNear f g) (nD n) := by
  have a1 : NZ n v 2 _ _ := NZ.mul h0 hv h.gg h.gg
  have a2 : NZ n v 4 _ _ := NZ.mul h0 hv h.gg d.gg
  have b1 : NZ n v 7 _ _ := NZ.sc h0 hv (dA_is hv h d) a1
  have b2 : NZ n v 7 _ _ := NZ.sc h0 hv (dB_is hv h) a2
  have b3 : NZ n v 7 _ _ := NZ.sc h0 hv (dC_is hv h d) (dX_is h0 hv h d)
  have b4 : NZ n v 7 _ _ := NZ.sc h0 hv (dE_is hv h) (dY_is h0 hv h d)
  have b5 := NI.add hv d.nu (NI.sm hv (-1) (NI.cst hv d.I3))
  have c : NZ n v 7 _ _ := NZ.mul h0 hv h.up' (NI.add hv (NI.add hv (NI.add hv b1 b2) (NI.add hv b3 b4)) b5)
  refine c.congr fun t _ => ?_
  unfold nD
  push_cast
  ring

/-! ### Far out -/

noncomputable def d1 (n t : ℝ) : ℝ := wA n * (ex t * av n t * av n t)
noncomputable def d2 (n t : ℝ) : ℝ := wB n * (ex t * avv n t * av n t)
noncomputable def d3 (n t : ℝ) : ℝ := wC n * (4 * (ex t * av n t * av n t * FHTNum.mid n t))
noncomputable def d4 (n t : ℝ) : ℝ := wC n * (8 * (ex t * av n t * lead n t) +
  -4 * (ex t * av n t * av n t * (av n t * Bg n t)))
noncomputable def d5 (n t : ℝ) : ℝ := wE n * (8 * (ex t * avv n t * av n t * FHTNum.mid n t) +
  4 * (ex t * av n t * av n t * midv n t))
noncomputable def d6 (n t : ℝ) : ℝ := wE n * (8 * (ex t * avv n t * lead n t + ex t * av n t * leadv n t) +
  (-12 * (ex t * avv n t * av n t * (av n t * Bg n t)) + -4 * (ex t * av n t * av n t * (av n t * Bgv n t))))

theorem dfar_eq (n t : ℝ) : dfive n t = d1 n t + d2 n t + (d3 n t + d4 n t) + (d5 n t + d6 n t + -1 * tlv n t) := by
  unfold dfive xx xxv d1 d2 d3 d4 d5 d6 wA wB wC wE
  ring

theorem nD_eq (h0 : 0 < n) (h1 : n < 1) (t : ℝ) : nD n t = dfive n t := by
  have x := ex_up t
  rw [dfar_eq]
  unfold d1 d2 d3 d4 d5 d6 nD nX nY
  rw [lead_form h0 h1, av_form, Bg_form, avv_form, Bgv_form, leadv_form, tlv_form]
  obtain ⟨E, hE⟩ : ∃ E, E = ex t := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = FHTZeros.up t := ⟨_, rfl⟩
  rw [← hE, ← hU] at x ⊢
  have x2 : E * U ^ 2 = U := by linear_combination U * x
  have x3 : E * U ^ 3 * E = U := by linear_combination (U * (E * U + 1)) * x
  linear_combination (-(wA n * FHTZeros.gg n t ^ 2 + wB n * (FHTZeros.gg n t * ggv n t) +
    wC n * (4 * FHTZeros.gg n t ^ 2 * FHTNum.mid n t + 8 * FHTZeros.gg n t * (intB n - FHTZeros.lam n t)) +
    wE n * (8 * FHTZeros.gg n t * ggv n t * FHTNum.mid n t + 4 * FHTZeros.gg n t ^ 2 * midv n t +
      8 * ggv n t * (intB n - FHTZeros.lam n t) + 8 * FHTZeros.gg n t * hhv n t))) * x2 +
    (wC n * (4 * FHTZeros.gg n t ^ 3 * FHTZeros.del n t) + wE n * (12 * FHTZeros.gg n t ^ 2 * ggv n t * FHTZeros.del n t +
      4 * FHTZeros.gg n t ^ 3 * delv n t)) * x3

theorem dFar_is (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) (h : FiveIs n v f)
    (d : DIs n v g) (c : CellD) (g5 : (dFar f g p c).g = true) : ∃ U, Fp (7 * (n + 1)) (fun s => if s ≤ 1 then 0 else
      ht n 7 (dfive n) s) U ∧ (dFar f g p c).Is v U := by
  obtain ⟨g6, g7⟩ := Sc.add_g g5
  obtain ⟨g8, g9⟩ := Sc.add_g g6
  obtain ⟨e1, e2⟩ := Sc.add_g g8
  obtain ⟨e3, e4⟩ := Sc.add_g g9
  obtain ⟨g10, g11⟩ := Sc.add_g g7
  obtain ⟨e5, e6⟩ := Sc.add_g g10
  have e7 := Sc.sm_g g11
  have ca := (av_po h0 h1).1
  have cb := (b_po h0 h1).1
  have cl := (lead_po h0 h1).1
  have cm := (mid_po h0 h1).1
  have ca' := (avv_po h0 h1).1
  have cb' := (Bgv_po h0 h1).1
  have cl' := (leadv_po h0 h1).1
  have cm' := (midv_po h0 h1).1
  have ce := ex_cont
  have Ea : FI n v n 1 _ _ := FI.mu hv h.E h.a (by ring)
  have Eaa : FI n v (2 * n) 2 _ _ := FI.mu hv Ea h.a (by ring)
  have Ev : FI n v (3 * n + 2) 3 _ _ := FI.mu hv h.E d.a (by ring)
  have Eva : FI n v (4 * n + 2) 4 _ _ := FI.mu hv Ev h.a (by ring)
  have G1 : FI n v (2 * n) 7 _ (d1 n) := FI.scu hv (dA_is hv h d) Eaa
  have G2 : FI n v (4 * n + 2) 7 _ (d2 n) := FI.scu hv (dB_is hv h) Eva
  have a3 : FI n v (4 * n + 1) 4 _ _ := FI.mu hv Eaa h.mid (by ring)
  have G3 : FI n v (4 * n + 1) 7 _ (d3 n) := (FI.scu hv (dC_is hv h d) (FI.sm hv 4 a3)).congr fun t _ => by
    unfold d3
    push_cast
    ring
  have a4 : FI n v (4 * n) 4 _ _ := FI.mu hv Ea h.lead (by ring)
  have b4 : FI n v (4 * n) 4 _ _ := FI.mu hv Eaa h.ab (by ring)
  have G4 : FI n v (4 * n) 7 _ (d4 n) := (FI.scu hv (dC_is hv h d)
    (FI.add hv (FI.sm hv 8 a4) (FI.sm hv (-4) b4))).congr fun t _ => by
      unfold d4
      push_cast
      ring
  have a5 : FI n v (6 * n + 3) 6 _ _ := FI.mu hv Eva h.mid (by ring)
  have b5 : FI n v (6 * n + 3) 6 _ _ := FI.mu hv Eaa d.mid (by ring)
  have G5 : FI n v (6 * n + 3) 7 _ (d5 n) := (FI.scu hv (dE_is hv h)
    (FI.add hv (FI.sm hv 8 a5) (FI.sm hv 4 b5))).congr fun t _ => by
      unfold d5
      push_cast
      ring
  have a6 : FI n v (6 * n + 2) 6 _ _ := FI.mu hv Ev h.lead (by ring)
  have b6 : FI n v (6 * n + 2) 6 _ _ := FI.mu hv Ea d.lead (by ring)
  have c6 : FI n v (6 * n + 2) 6 _ _ := FI.mu hv Eva h.ab (by ring)
  have ab2 : FI n v (4 * n + 2) 4 _ _ := FI.mu hv h.a d.b (by ring)
  have d6' : FI n v (6 * n + 2) 6 _ _ := FI.mu hv Eaa ab2 (by ring)
  have G6 : FI n v (6 * n + 2) 7 _ (d6 n) := (FI.scu hv (dE_is hv h)
    (FI.add hv (FI.sm hv 8 (FI.add hv a6 b6)) (FI.add hv (FI.sm hv (-12) c6) (FI.sm hv (-4) d6')))).congr
      fun t _ => by
      unfold d6
      push_cast
      ring
  have c1 : Continuous (d1 n) := by
    unfold d1
    fun_prop
  have c2 : Continuous (d2 n) := by
    unfold d2
    fun_prop
  have c3 : Continuous (d3 n) := by
    unfold d3
    fun_prop
  have c4 : Continuous (d4 n) := by
    unfold d4
    fun_prop
  have c5 : Continuous (d5 n) := by
    unfold d5
    fun_prop
  have c6' : Continuous (d6 n) := by
    unfold d6
    fun_prop
  obtain ⟨i1, j1⟩ := FI.int (Q := 7 * (n + 1)) h0 hv hp G1 c1 (by push_cast; ring) e1
  obtain ⟨i2, j2⟩ := FI.int (Q := 7 * (n + 1)) h0 hv hp G2 c2 (by push_cast; ring) e2
  obtain ⟨i3, j3⟩ := FI.int (Q := 7 * (n + 1)) h0 hv hp G3 c3 (by push_cast; ring) e3
  obtain ⟨i4, j4⟩ := FI.int (Q := 7 * (n + 1)) h0 hv hp G4 c4 (by push_cast; ring) e4
  obtain ⟨i5, j5⟩ := FI.int (Q := 7 * (n + 1)) h0 hv hp G5 c5 (by push_cast; ring) e5
  obtain ⟨i6, j6⟩ := FI.int (Q := 7 * (n + 1)) h0 hv hp G6 c6' (by push_cast; ring) e6
  obtain ⟨i7, j7⟩ := FI.int (Q := 7 * (n + 1)) h0 hv hp d.tl (tlv_po h0 h1).1 (by push_cast; ring) e7
  refine ⟨_, (((j1.add j2).add (j3.add j4)).add ((j5.add j6).add (j7.smul (-1)))).congr fun s s0 => ?_,
    (((i1.add hv i2).add hv (i3.add hv i4)).add hv ((i5.add hv i6).add hv (i7.sm hv (-1)))).congr (by push_cast; rfl)⟩
  by_cases s1 : s ≤ 1
  · simp [s1]
  · simp only [s1, ite_false]
    unfold ht
    rw [dfar_eq]
    ring

/-! ### The value -/

theorem dfive_value (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) (hR : 0 < p.R)
    (hF : Free [2, 3, 4, 5, 6, 7] n) (h : FiveIs n v f) (d : DIs n v g) (c : CellD)
    (gt : (dFiveV f g p c).g = true) :
    (dFiveV f g p c).Is v ((5 / 4 : ℝ) ^ (7 * (n + 1) - 3) / mu4 n ^ 7 * dFiveN n) := by
  obtain ⟨g1, g2⟩ := Sc.add_g gt
  obtain ⟨W, b, b'⟩ := dFar_is h0 h1 hv hp h d c g2
  have e : nD n = dfive n := funext (nD_eq h0 h1)
  have nr : NZ n v 7 (dNear f g) (dfive n) := e ▸ dNear_is h0 hv h d
  obtain ⟨V, co, a, -, -, a'⟩ := Nm.Is.value h0 hv hp hR nr (ht_cont (dfive_cont h0 h1) n 7)
    (fun j i q => q.2) 4 7 (Q := 7 * (n + 1)) (by push_cast; ring) (by unfold jJ; push_cast; linarith)
    (fun j i hij => by
      have := d_free h0 h1 hF (j := j) (m := i) ⟨Nat.zero_le _, hij⟩
      push_cast
      intro z
      exact this (by linarith)) (Nm.val_g g1)
  have v1 := a' false fun _ _ => false
  have sk : skipped n 4 7 (fun _ _ => false) co = 0 := by simp [skipped]
  rw [sk, sub_zero] at v1
  have sc := (Fp.scale (T := 5 / 4) (by norm_num) (dFiveN_spec h0 h1 hF)).smul (1 / mu4 n ^ 7)
  have eq := ((a.add b).congr (g := fun s => 1 / mu4 n ^ 7 * dFiveDensity n (5 / 4 * s)) fun s s0 => by
    rw [show dFiveDensity n (5 / 4 * s) = dfive n (5 / 4 * s) from d_five_phases h0 h1 (by linarith)]
    unfold ht
    by_cases s1 : s ≤ 1
    · simp only [s1, ite_true]
      ring
    · simp only [s1, ite_false]
      ring).unique sc
  refine (v1.add hv b').congr ?_
  rw [show (5 / 4 : ℝ) ^ (7 * (n + 1) - 3) / mu4 n ^ 7 * dFiveN n =
    1 / mu4 n ^ 7 * ((5 / 4 : ℝ) ^ (7 * (n + 1) - 3) * dFiveN n) by ring, ← eq]
  simp [pf]

/-- One cell: D₅ ≠ 0 for |R n − N₀| ≤ W. -/
theorem dcell_ne (c : CellA) (E : List V4) (d : CellD) (hR : 0 < c.p.R) (hW : 0 < c.p.W)
    (gt : (dFiveV (five c E) (dchain c.p (five c E) d) c.p d).ne = true) (h0 : 0 < n) (h1 : n < 1)
    (hF : Free [2, 3, 4, 5, 6, 7] n) (lo : ((c.p.N0 - c.p.W : ℤ) : ℝ) ≤ c.p.R * n)
    (hi : c.p.R * n ≤ ((c.p.N0 + c.p.W : ℤ) : ℝ)) : dFiveN n ≠ 0 := by
  have W0 : (0 : ℝ) < c.p.W := by exact_mod_cast hW
  push_cast at lo hi
  obtain ⟨v, hx⟩ : ∃ v : ℝ, v = (c.p.R * n - c.p.N0) / c.p.W := ⟨_, rfl⟩
  have hv : |v| ≤ 1 := by
    rw [hx, abs_div, abs_of_pos W0, div_le_one W0, abs_le]
    constructor <;> linarith
  have hp : c.p.At n v := by
    show (c.p.R : ℝ) * n = c.p.N0 + c.p.W * _
    rw [hx]
    field_simp
    ring
  have fi := five_is h0 h1 hv c E hp hR
  have := (dfive_value h0 h1 hv hp hR hF fi (dchain_is h0 h1 hv hp fi d) d (Bool.and_eq_true_iff.1 gt).1).ne hv gt
  intro z
  rw [z] at this
  simp at this

end FHTZeros.TM
