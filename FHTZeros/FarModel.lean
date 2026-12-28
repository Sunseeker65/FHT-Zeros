import FHTZeros.Cheb
import FHTZeros.Compare

/-!
# The functions far out are correct

`Fm.Is v k m f`: for s ≥ 1 the function f(s)/s^k is, up to the error, the Laurent polynomial of the
program at the points z of the unit circle with 1/s = (2 + z + 1/z)/4.
-/

namespace FHTZeros.TM
open Set Filter Topology MeasureTheory
set_option linter.unusedVariables false

def Fm.Is (v k : ℝ) (m : Fm) (f : ℝ → ℝ) : Prop := m.g = true → ∀ s : ℝ, 1 ≤ s → ∀ z : ℂ, ‖z‖ = 1 →
  ((4 / s - 2 : ℝ) : ℂ) = z + z⁻¹ →
    m.r.Has z (v : ℂ) (fun a => ‖a‖) (2 * nN - 1) (z ^ (nN - 1) * (((dD : ℝ) * (f s / s ^ k) : ℝ) : ℂ))

variable {v k l n : ℝ} {f g : ℝ → ℝ}

theorem Fm.Is.congr {m : Fm} (h : m.Is v k f) (e : ∀ s, 1 ≤ s → f s = g s) : m.Is v k g :=
  fun q s hs z hz hX => by
    rw [← e s hs]
    exact h q s hs z hz hX

/-- Every s ≥ 1 belongs to a point of the unit circle. -/
theorem circle {s : ℝ} (hs : 1 ≤ s) : ∃ z : ℂ, ‖z‖ = 1 ∧ ((4 / s - 2 : ℝ) : ℂ) = z + z⁻¹ := by
  have s0 : 0 < s := one_pos.trans_le hs
  have h1 : 2 / s ≤ 2 := by
    rw [div_le_iff₀ s0]
    linarith
  have h2 : 0 < 2 / s := by positivity
  refine ⟨Complex.exp ((Real.arccos (2 / s - 1) : ℝ) * Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
  rw [← Complex.exp_neg, ← neg_mul, ← Complex.two_cos, ← Complex.ofReal_cos,
    Real.cos_arccos (by linarith) (by linarith)]
  push_cast
  ring

/-! ### Linear operations and products -/

theorem Fm.Is.add (hv : |v| ≤ 1) {a b : Fm} (ha : a.Is v k f) (hb : b.Is v k g) :
    (a.add b).Is v k fun s => f s + g s := fun q s hs z hz hX => by
  have q' : a.g = true ∧ b.g = true := by simpa [Fm.add] using q
  have h := (ha q'.1 s hs z hz hX).add (size_cx hz hv) (hb q'.2 s hs z hz hX)
  have e : z ^ (nN - 1) * (((dD : ℝ) * ((f s + g s) / s ^ k) : ℝ) : ℂ) =
      z ^ (nN - 1) * (((dD : ℝ) * (f s / s ^ k) : ℝ) : ℂ) + z ^ (nN - 1) * (((dD : ℝ) * (g s / s ^ k) : ℝ) : ℂ) := by
    rw [← mul_add, ← Complex.ofReal_add]
    congr 2
    ring
  rw [e]
  exact h

theorem Fm.Is.sm (hv : |v| ≤ 1) {a : Fm} (c : ℤ) (ha : a.Is v k f) :
    (a.sm c).Is v k fun s => c * f s := fun q s hs z hz hX => by
  have h := (ha q s hs z hz hX).sm (size_cx hz hv) c
  have e : z ^ (nN - 1) * (((dD : ℝ) * (c * f s / s ^ k) : ℝ) : ℂ) =
      (c : ℂ) * (z ^ (nN - 1) * (((dD : ℝ) * (f s / s ^ k) : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [e]
  exact h

theorem Fm.Is.sc (hv : |v| ≤ 1) {a : Fm} {c : Sc} {x : ℝ} (hc : c.Is v x) (ha : a.Is v k f) :
    (Fm.sc c a).Is v k fun s => x * f s := fun q s hs z hz hX => by
  have q' : (c.g = true ∧ a.g = true) ∧ c.r.n * a.r.n < hH := by simpa [Fm.sc, Nat.blt_eq] using q
  have h := ha q'.1.2 s hs z hz hX
  have w := hc q'.1.1
  have S := size_cx hz hv
  -- the scalar as a row over the complex numbers
  have w' : c.r.Has z (v : ℂ) (fun a => ‖a‖) 1 (((dD : ℝ) * x : ℝ) : ℂ) := by
    refine ⟨w.ok, ?_⟩
    have b := w.h
    have t := w.ok.l
    cases hF : c.r.F with
    | nil =>
      rw [hF] at b
      simp only [eL, sub_zero] at b ⊢
      rwa [Complex.norm_real, Real.norm_eq_abs]
    | cons y t' =>
      rw [hF] at b t
      have : t' = [] := List.eq_nil_of_length_eq_zero (by simpa using t)
      rw [this] at b ⊢
      simp only [eL, mul_zero, add_zero] at b ⊢
      rw [← ev4_cast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact b
  have r := Rep.mul (x := z) (v := (v : ℂ)) (M := 0) (M' := 2 * nN - 2) w'.ok (h.ok.mono (by unfold nN; norm_num))
  refine Rep.mk S (r.mono (by unfold nN; norm_num) le_rfl) q'.2 ?_
  have e := w'.erm S h
  have e2 : ((dD : ℕ) : ℂ) * (z ^ (nN - 1) * (((dD : ℝ) * (x * f s / s ^ k) : ℝ) : ℂ)) =
      (((dD : ℝ) * x : ℝ) : ℂ) * (z ^ (nN - 1) * (((dD : ℝ) * (f s / s ^ k) : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [e2]
  exact e

theorem eL_split {A : Type*} [CommRing A] (x v : A) : ∀ (j : ℕ) (l : List V4),
    eL x v l = eL x v (l.take j) + x ^ j * eL x v (l.drop j)
  | 0, l => by simp [eL]
  | j + 1, [] => by simp [eL]
  | j + 1, a :: l => by
      rw [List.take_succ_cons, List.drop_succ_cons, eL, eL, eL_split x v j l]
      ring

theorem len_dec : ∀ (M N : ℕ), (dec M N).1.length = M
  | 0, _ => rfl
  | M + 1, N => by simp only [dec, List.length_cons, len_dec M]

/-- A row with an offset is a natural number, and its digits give the sum of the sizes. -/
theorem nat_row (l : List V4) (hn : nL l < hD) : ∃ V : ℕ, (V : ℤ) = pkL l + (hD * (m4 * onM l.length) : ℕ) ∧
    V < bB7 ^ l.length ∧ absS hD lHD V (Nat.mul m4 (onM l.length)) = nL l := by
  obtain ⟨L, hL⟩ : ∃ L : List V7, L = l.map fun w => ⟨dD * w.a, dD * w.b, dD * w.c, dD * w.d, 0, 0, 0⟩ := ⟨_, rfl⟩
  have d0 : (dD : ℤ) ≠ 0 := by unfold dD; norm_num
  have dp : 0 < dD := by unfold dD; norm_num
  have len : L.length = l.length := by rw [hL, List.length_map]
  have c : cut l.length L = l := by
    rw [hL]
    clear hn hL len
    induction l with
    | nil => rfl
    | cons w l ih =>
      simp only [List.length_cons, List.map_cons, cut, ih, V7.dv, Int.mul_ediv_cancel_left _ d0]
  have n7 : nL7 L = dD * nL l := by
    rw [hL]
    clear hn hL len c
    induction l with
    | nil => simp [nL7, nL]
    | cons w l ih =>
      simp only [nL7, nL, List.map_cons, List.sum_cons, V7.n, V4.n, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_zero] at *
      rw [ih]
      ring
  have hd : hH = dD * hD := by exact_mod_cast hH_eq
  have nh : nL7 L < hH := by
    rw [n7, hd]
    exact Nat.mul_lt_mul_of_pos_left hn dp
  obtain ⟨a, b⟩ := low_ok (M := l.length) len.le nh
  rw [c] at a b
  refine ⟨_, ?_, ?_, a⟩
  · rw [Int.subNatNat_eq_coe] at b
    rw [← b]
    show _ = _ - ((hD * (m4 * onM l.length) : ℕ) : ℤ) + _
    ring
  · rw [rnd_vc len.le nh, bB7_eq, ← pow_mul]
    refine vc_lt fun i hi => ?_
    have := (dgn_eq len.le nh hi).2
    have q := Nat.div_le_self (dgn L i) dD
    rcases lw_01 i with e | e <;> rw [e] <;> omega

/-- The words k, …, k + L − 1 of a row. -/
theorem window (F : List V4) (k L : ℕ) (hF : k + L ≤ F.length) (hn : nL F < hD) {U : ℕ}
    (hU : (U : ℤ) = pkL F + (hD * (m4 * onM F.length) : ℕ)) :
    ((lo (sM L) (Nat.shiftRight U (sM k)) : ℕ) : ℤ) = pkL ((F.drop k).take L) + (hD * (m4 * onM L) : ℕ) ∧
    absS hD lHD (lo (sM L) (Nat.shiftRight U (sM k))) (Nat.mul m4 (onM L)) = nL ((F.drop k).take L) ∧
    nL F = nL (F.take k) + nL ((F.drop k).take L) + nL ((F.drop k).drop L) := by
  have app : ∀ (j : ℕ) (l : List V4), nL l = nL (l.take j) + nL (l.drop j) := by
    intro j l
    unfold nL
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have n1 := app k F
  have n2 := app L (F.drop k)
  have l1 : (F.take k).length = k := by rw [List.length_take]; omega
  have l2 : ((F.drop k).take L).length = L := by rw [List.length_take, List.length_drop]; omega
  obtain ⟨V1, a1, b1, _⟩ := nat_row (F.take k) (by omega)
  obtain ⟨V2, a2, b2, c2⟩ := nat_row ((F.drop k).take L) (by omega)
  obtain ⟨V3, a3, b3, _⟩ := nat_row ((F.drop k).drop L) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, m = ((F.drop k).drop L).length := ⟨_, rfl⟩
  have l3 : F.length = k + (L + m) := by rw [hm, List.length_drop, List.length_drop]; omega
  rw [l1] at a1 b1
  rw [l2] at a2 b2 c2
  rw [← hm] at a3
  have on : ∀ a b : ℕ, onM (a + b) = onM a + bB7 ^ a * onM b := by
    intro a b
    rw [onM_vc, onM_vc, onM_vc, Finset.sum_range_add, Finset.mul_sum]
    simp only [pow_add]
  have pk : ∀ (j : ℕ) (l : List V4), pkL l = pkL (l.take j) + (bB7 : ℤ) ^ j * pkL (l.drop j) := by
    intro j l
    rw [pkL_ev, pkL_ev, pkL_ev]
    exact eL_split _ _ j l
  have key : U = V1 + bB7 ^ k * (V2 + bB7 ^ L * V3) := by
    have : (U : ℤ) = V1 + (bB7 : ℤ) ^ k * (V2 + (bB7 : ℤ) ^ L * V3) := by
      rw [hU, a1, a2, a3, l3, on, on, pk k F, pk L (F.drop k)]
      push_cast
      ring
    exact_mod_cast this
  have p : ∀ j, 0 < bB7 ^ j := fun j => pow_pos (by rw [bB7_eq]; exact pow_pos bB_pos _) _
  have V : lo (sM L) (Nat.shiftRight U (sM k)) = V2 := by
    rw [lo_eq, shr_eq, ← bB7_two, ← bB7_two, key, Nat.add_mul_div_left _ _ (p k), Nat.div_eq_of_lt b1, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b2]
  rw [V]
  exact ⟨a2, c2, by omega⟩

theorem Fm.Is.mul (hv : |v| ≤ 1) {a b : Fm} (ha : a.Is v k f) (hb : b.Is v l g) :
    (a.mul b).Is v (k + l) fun s => f s * g s := fun q s hs z hz hX => by
  have q' : (a.g = true ∧ b.g = true) ∧ (a.r.n * b.r.n < hH ∧ (mkR (4 * nN - 3) (a.r.P * b.r.P) (erm a.r b.r)).n < hD) := by
    have q0 : (a.g && b.g && (Nat.blt (a.r.n * b.r.n) hH && Nat.blt (mkR (4 * nN - 3) (a.r.P * b.r.P) (erm a.r b.r)).n hD)) = true := q
    simpa only [Bool.and_eq_true, Nat.blt_eq] using q0
  have h := ha q'.1.1 s hs z hz hX
  have h' := hb q'.1.2 s hs z hz hX
  have S := size_cx hz hv
  have nn : nN = 40 := rfl
  have s0 : 0 < s := one_pos.trans_le hs
  have r := Rep.mul (x := z) (v := (v : ℂ)) (M := 2 * nN - 2) (M' := 2 * nN - 2) (h.ok.mono (by omega))
    (h'.ok.mono (by omega))
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = f s * g s / s ^ (k + l) := ⟨_, rfl⟩
  have t := Rep.mk (p := z ^ (2 * (nN - 1)) * (((dD : ℝ) * F : ℝ) : ℂ)) S
    (r.mono (M' := 4 * nN - 3) (by omega) le_rfl) q'.2.1 (e := erm a.r b.r) (by
      have e := h.erm S h'
      have e2 : ((dD : ℕ) : ℂ) * (z ^ (2 * (nN - 1)) * (((dD : ℝ) * F : ℝ) : ℂ)) =
          (z ^ (nN - 1) * (((dD : ℝ) * (f s / s ^ k) : ℝ) : ℂ)) *
            (z ^ (nN - 1) * (((dD : ℝ) * (g s / s ^ l) : ℝ) : ℂ)) := by
        have : F = f s / s ^ k * (g s / s ^ l) := by
          rw [hF, Real.rpow_add s0]
          field_simp
        rw [this, two_mul, pow_add]
        push_cast
        ring
      rw [e2]
      exact e)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = mkR (4 * nN - 3) (a.r.P * b.r.P) (erm a.r b.r) := ⟨_, rfl⟩
  have qn := q'.2.2
  have lQ : Q.F.length = 4 * nN - 3 := by rw [hQ]; exact len_dec _ _
  rw [← hQ] at t qn
  obtain ⟨L, hL⟩ : ∃ L, L = Q.F.drop (nN - 1) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = (Q.P + (hD * (m4 * onM (4 * nN - 3)) : ℕ)).toNat := ⟨_, rfl⟩
  have nF : nL Q.F < hD := t.ok.n.trans_lt qn
  have U1 : (U : ℤ) = pkL Q.F + (hD * (m4 * onM Q.F.length) : ℕ) := by
    obtain ⟨V, v1, _⟩ := nat_row Q.F nF
    rw [hU, t.ok.P, ← lQ, Int.toNat_of_nonneg]
    rw [← v1]
    exact Nat.cast_nonneg _
  obtain ⟨w1, w2, w3⟩ := window Q.F (nN - 1) (2 * nN - 1) (by omega) nF U1
  rw [← hL] at w1 w2 w3
  obtain ⟨V, hV⟩ : ∃ V, V = lo (sM (2 * nN - 1)) (Nat.shiftRight U (sM (nN - 1))) := ⟨_, rfl⟩
  rw [← hV] at w1 w2
  have R : (a.mul b).r = ⟨Int.subNatNat V (hD * (m4 * onM (2 * nN - 1))), L.take (2 * nN - 1),
      absS hD lHD V (Nat.mul m4 (onM (2 * nN - 1))), Q.e + (Q.n - absS hD lHD V (Nat.mul m4 (onM (2 * nN - 1))))⟩ := by
    rw [hL, hV, hU, hQ]
    rfl
  have er : Q.e + nL (Q.F.take (nN - 1)) + nL (L.drop (2 * nN - 1)) ≤ Q.e + (Q.n - nL (L.take (2 * nN - 1))) := by
    have := t.ok.n
    omega
  rw [R, w2]
  refine ⟨⟨?_, le_rfl, ?_⟩, ?_⟩
  · show Int.subNatNat V _ = pkL (L.take (2 * nN - 1))
    rw [Int.subNatNat_eq_coe, w1]
    ring
  · show (L.take (2 * nN - 1)).length ≤ _
    rw [List.length_take]
    exact min_le_left _ _
  · show ‖z ^ (nN - 1) * (((dD : ℝ) * (f s * g s / s ^ (k + l)) : ℝ) : ℂ) - eL z (v : ℂ) (L.take (2 * nN - 1))‖ ≤ _
    rw [← hF]
    have e1 := eL_split z (v : ℂ) (nN - 1) Q.F
    rw [← hL, eL_split z (v : ℂ) (2 * nN - 1) L] at e1
    have a1 := S.eL (Q.F.take (nN - 1))
    have a2 := S.eL (L.drop (2 * nN - 1))
    have a3 := t.h
    rw [e1] at a3
    have e2 : z ^ (nN - 1) * (z ^ (nN - 1) * (((dD : ℝ) * F : ℝ) : ℂ) - eL z (v : ℂ) (L.take (2 * nN - 1))) =
        (z ^ (2 * (nN - 1)) * (((dD : ℝ) * F : ℝ) : ℂ) - (eL z (v : ℂ) (Q.F.take (nN - 1)) + z ^ (nN - 1) *
          (eL z (v : ℂ) (L.take (2 * nN - 1)) + z ^ (2 * nN - 1) * eL z (v : ℂ) (L.drop (2 * nN - 1))))) +
        (eL z (v : ℂ) (Q.F.take (nN - 1)) +
          z ^ (nN - 1) * (z ^ (2 * nN - 1) * eL z (v : ℂ) (L.drop (2 * nN - 1)))) := by
      rw [two_mul (nN - 1), pow_add]
      ring
    have e3 : ‖z ^ (nN - 1) * (z ^ (nN - 1) * (((dD : ℝ) * F : ℝ) : ℂ) - eL z (v : ℂ) (L.take (2 * nN - 1)))‖ =
        ‖z ^ (nN - 1) * (((dD : ℝ) * F : ℝ) : ℂ) - eL z (v : ℂ) (L.take (2 * nN - 1))‖ := by
      rw [norm_mul, norm_pow, hz, one_pow, one_mul]
    have e4 : ‖z ^ (nN - 1) * (z ^ (2 * nN - 1) * eL z (v : ℂ) (L.drop (2 * nN - 1)))‖ =
        ‖eL z (v : ℂ) (L.drop (2 * nN - 1))‖ := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, hz, one_pow, one_pow, one_mul, one_mul]
    rw [← e3, e2]
    refine (norm_add_le _ _).trans ((add_le_add a3 ((norm_add_le _ _).trans (add_le_add a1 (e4.le.trans a2)))).trans ?_)
    rw [← add_assoc]
    exact_mod_cast er

/-! ### Chebyshev sums as models -/

theorem mkA_is (hv : |v| ≤ 1) {A : List V4} {e : ℕ} {b : Bool} (hA : A.length = nN)
    (h : b = true → ∀ s, 1 ≤ s → |(dD : ℝ) * (f s / s ^ k) - chE v (4 / s - 2) 0 A| ≤ e) :
    (mkA A e b).Is v k f := fun q s hs z hz hX => by
  have z0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  have A0 : A ≠ [] := by
    intro h
    rw [h] at hA
    exact absurd hA (by unfold nN; decide)
  refine ⟨⟨rfl, le_rfl, ?_⟩, ?_⟩
  · show (symL A).length ≤ _
    rw [symL_len A A0, hA]
  · show ‖_ - eL z (v : ℂ) (symL A)‖ ≤ (e : ℝ)
    rw [symL_z z0 hX, hA, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_pow, hz, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact h q s hs

theorem chE_bdd (hv : |v| ≤ 1) (A : List V4) {s : ℝ} (hs : 1 ≤ s) : |chE v (4 / s - 2) 0 A| ≤ nL (symL A) := by
  obtain ⟨z, hz, hX⟩ := circle hs
  have z0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  have := (size_cx hz hv).eL (symL A)
  rwa [symL_z z0 hX, norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs] at this

theorem chE_zero (v X : ℝ) : ∀ m k : ℕ, chE v X k (List.replicate m V4.z) = 0
  | 0, _ => rfl
  | m + 1, k => by
      rw [List.replicate_succ, chE, chE_zero v X m (k + 1), ev4_z]
      simp

theorem Fm.one_is (hv : |v| ≤ 1) : Fm.one.Is v 0 fun _ => 1 := by
  refine mkA_is hv rfl fun _ s hs => le_of_eq ?_
  rw [chE, chE_zero]
  simp only [add_zero, Real.rpow_zero]
  simp only [cc, ev4]
  unfold dD
  norm_num

theorem expF_zero (v : ℝ) (k : ℝ) : (⟨Row.zero, true⟩ : Fm).Is v k fun _ => 0 := fun _ s hs z hz hX =>
  ⟨Row.Ok.zero _, by simp [Row.zero, eL]⟩

theorem Fm.Is.at1 {m : Fm} (h : m.Is v k f) : m.at1.Is v (f 1) := fun q => by
  have a := (h q 1 le_rfl 1 (by simp) (by norm_num)).h
  refine has_one ?_
  rw [one_pow, one_mul, Real.one_rpow, div_one] at a
  have e : eL (1 : ℂ) (v : ℂ) m.r.F = ((ev4 v (sumW m.r.F) : ℝ) : ℂ) := by
    generalize m.r.F = l
    induction l with
    | nil => simp [eL, sumW, ev4_z]
    | cons w l ih =>
      rw [eL, ih, sumW, ev4_add, ← ev4_cast]
      push_cast
      ring
  rwa [e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at a

/-! ### The three differential equations -/

variable {p : Pl}

theorem k_val (hp : p.At n v) (ka kb : ℤ) : (p.k ka kb).val v = p.R * (ka * n + kb) := by
  have h : (p.R : ℝ) * n = p.N0 + p.W * v := hp
  unfold Pl.k Af.val
  push_cast
  linear_combination (-(ka : ℝ)) * h

theorem neg_val (q : Af) (v : ℝ) : q.neg.val v = -q.val v := by
  unfold Af.neg Af.val
  push_cast
  ring

theorem rate_val (h : p.ev = true) : p.rate.val v = p.R * (5 / 2) := by
  have h' : 2 * (p.R / 2) = p.R := by simpa [Pl.ev] using h
  have e : (2 : ℝ) * ((p.R / 2 : ℕ) : ℝ) = p.R := by exact_mod_cast h'
  unfold Pl.rate Af.val
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_zero]
  linarith

/-- The function of the Chebyshev sum and its derivative. -/
theorem sum_deriv (v k : ℝ) (A : List V4) {s : ℝ} (hs : 1 ≤ s) :
    HasDerivAt (fun s => s ^ k * chE v (4 / s - 2) 0 A)
      (s ^ k * (k * (1 / s) * chE v (4 / s - 2) 0 A - (1 / s) ^ 2 * (4 * chD v (4 / s - 2) 0 A))) s := by
  have s0 : 0 < s := one_pos.trans_le hs
  have x : HasDerivAt (fun s : ℝ => 4 / s - 2) (-4 / s ^ 2) s := by
    have := ((hasDerivAt_inv s0.ne').const_mul 4).sub_const 2
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · ring
    · simp [div_eq_mul_inv]
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun X => chE v X 0 A := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : ℝ, F' = chD v (4 / s - 2) 0 A := ⟨_, rfl⟩
  have c0 : HasDerivAt F F' (4 / s - 2) := by
    rw [hF, hF']
    exact chE_deriv v (4 / s - 2) A 0
  have c := HasDerivAt.comp s c0 x
  have d := (Real.hasDerivAt_rpow_const (p := k) (Or.inl s0.ne')).mul c
  have e : (fun s => s ^ k * chE v (4 / s - 2) 0 A) = (fun s => s ^ k) * (F ∘ fun s => 4 / s - 2) := by
    rw [hF]
    rfl
  rw [e, ← hF', show chE v (4 / s - 2) 0 A = F (4 / s - 2) by rw [hF]]
  refine d.congr_deriv ?_
  have : s ^ (k - 1) = s ^ k * (1 / s) := by
    rw [Real.rpow_sub_one s0.ne']
    ring
  simp only [Function.comp]
  rw [this]
  ring

theorem tC_eq : ∀ m : ℕ, tC m = tcN m / 5 ^ (m + 1)
  | 0 => by norm_num [tC, tcN]
  | m + 1 => by
      rw [tC, tC_eq m, tcN]
      push_cast
      field_simp
      ring

/-- The remainder, for the equation in s. -/
theorem resid_s (hv : |v| ≤ 1) {al be : Af} {b1 b2 : ℤ} {A : List V4} {G : Fm} {R : ℕ}
    (hG : G.Is v l g) (hg : G.g = true) (ok : (resid R al be b1 b2 A G.r).2 = true) {s : ℝ} (hs : 1 ≤ s) :
    |(al.val v + be.val v * (1 / s)) * chE v (4 / s - 2) 0 A +
      R * (b1 * (1 / s) + b2 * (1 / s) ^ 2) * (4 * chD v (4 / s - 2) 0 A) - R * ((dD : ℝ) * (g s / s ^ l))| ≤
      R * (((resid R al be b1 b2 A G.r).1 : ℕ) : ℝ) := by
  obtain ⟨z, hz, hX⟩ := circle hs
  exact resid_ok hv hz hX (hG hg s hs z hz hX) ok (by ring)

theorem resid_len {al be : Af} {b1 b2 : ℤ} {A : List V4} {G : Row} {R : ℕ}
    (ok : (resid R al be b1 b2 A G).2 = true) : A.length = nN ∧ 0 < R := by
  have h : (_ && Nat.beq A.length nN && Nat.blt 0 R) = true := ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1.2, by simpa [Nat.blt_eq] using h.2⟩

/-- **f' = (5/2) f − s^n g with e^(−5s/2) f → 0.** -/
theorem Fm.Is.tl (hv : |v| ≤ 1) (hp : p.At n v) {ka kb : ℕ} {A : List V4} {G : Fm} (hG : G.Is v l g)
    (hk : (ka : ℝ) * n + kb = l + n) (hf : ∀ s, 1 ≤ s → HasDerivAt f (5 / 2 * f s - s ^ n * g s) s)
    (hl : Tendsto (fun s => Real.exp (-(5 / 2) * s) * f s) atTop (𝓝 0)) :
    (Fm.tl p ka kb A G).Is v (l + n) f := by
  obtain ⟨m, hm⟩ : ∃ m, m = (ka * (p.N0 + p.W.natAbs) + kb * p.R + p.R - 1).toNat / p.R := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = resid p.R p.rate (p.k ka kb).neg 0 1 A G.r := ⟨_, rfl⟩
  have D : Fm.tl p ka kb A G = mkA A (r.1 * tcN m / 5 ^ (m + 1) + 1) (G.g && r.2 && p.ev &&
    decide ((ka : ℤ) * p.N0 + ka * p.W.natAbs + kb * p.R ≤ m * p.R)) := by
    rw [hr, hm]
    rfl
  intro q
  rw [D] at q ⊢
  have q' : ((G.g = true ∧ r.2 = true) ∧ p.ev = true) ∧
      (ka : ℤ) * p.N0 + ka * p.W.natAbs + kb * p.R ≤ m * p.R := by simpa [mkA] using q
  obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := q'
  have q2' := q2
  rw [hr] at q2'
  obtain ⟨hA, hR⟩ := resid_len q2'
  have R0 : (0 : ℝ) < p.R := by exact_mod_cast hR
  refine mkA_is hv hA (fun _ s hs => ?_) q
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun s => (dD : ℝ) * f s - s ^ (l + n) * chE v (4 / s - 2) 0 A := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ, ρ = fun s => s ^ (l + n) * ((5 / 2 - (l + n) * (1 / s)) * chE v (4 / s - 2) 0 A +
    (1 / s) ^ 2 * (4 * chD v (4 / s - 2) 0 A) - (dD : ℝ) * (g s / s ^ l)) := ⟨_, rfl⟩
  have dE : ∀ s, 1 ≤ s → HasDerivAt E (5 / 2 * E s + ρ s) s := by
    intro s hs
    have s0 : 0 < s := one_pos.trans_le hs
    rw [hE, hρ]
    refine (((hf s hs).const_mul (dD : ℝ)).sub (sum_deriv v (l + n) A hs)).congr_deriv ?_
    have : s ^ (l + n) * (g s / s ^ l) = s ^ n * g s := by
      have := (Real.rpow_pos_of_pos s0 l).ne'
      rw [Real.rpow_add s0]
      field_simp
    linear_combination (dD : ℝ) * this
  have bρ : ∀ s, 1 ≤ s → |ρ s| ≤ (r.1 : ℝ) * s ^ (l + n) := by
    intro s hs
    have s0 : 0 < s := one_pos.trans_le hs
    have h := resid_s hv hG q1 q2' hs
    rw [← hr, rate_val q3, neg_val, k_val hp] at h
    rw [show ((p.R : ℝ) * (5 / 2) + -(p.R * (((ka : ℕ) : ℤ) * n + ((kb : ℕ) : ℤ))) * (1 / s)) * chE v (4 / s - 2) 0 A +
      p.R * (((0 : ℤ) : ℝ) * (1 / s) + ((1 : ℤ) : ℝ) * (1 / s) ^ 2) * (4 * chD v (4 / s - 2) 0 A) -
        p.R * ((dD : ℝ) * (g s / s ^ l)) = p.R * ((5 / 2 - (l + n) * (1 / s)) * chE v (4 / s - 2) 0 A +
    (1 / s) ^ 2 * (4 * chD v (4 / s - 2) 0 A) - (dD : ℝ) * (g s / s ^ l)) by
        rw [← hk]
        push_cast
        ring, abs_mul, abs_of_pos R0] at h
    have h' := le_of_mul_le_mul_left h R0
    rw [hρ]
    show |s ^ (l + n) * _| ≤ _
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos s0 _), mul_comm]
    exact mul_le_mul_of_nonneg_right h' (Real.rpow_pos_of_pos s0 _).le
  have km : l + n ≤ m := by
    rw [← hk]
    have a : (((ka : ℤ) * p.N0 + ka * p.W.natAbs + kb * p.R : ℤ) : ℝ) ≤ ((m * p.R : ℤ) : ℝ) := by exact_mod_cast q4
    have b : (p.W : ℝ) * v ≤ |(p.W : ℝ)| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hv
    have c : (p.R : ℝ) * n = p.N0 + p.W * v := hp
    have d := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg ka : (0 : ℝ) ≤ ka)
    push_cast [Nat.cast_natAbs] at a
    refine le_of_mul_le_mul_right (a := (p.R : ℝ)) ?_ R0
    linear_combination a + d + ka * c
  have lE : Tendsto (fun s => Real.exp (-(5 / 2) * s) * E s) atTop (𝓝 0) := by
    have b : Tendsto (fun s : ℝ => Real.exp (-(5 / 2) * s) * (s ^ (l + n) * chE v (4 / s - 2) 0 A)) atTop (𝓝 0) := by
      have a := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (l + n) (5 / 2) (by norm_num)).const_mul
        (nL (symL A) : ℝ)
      rw [mul_zero] at a
      refine squeeze_zero_norm' ?_ a
      filter_upwards [eventually_ge_atTop 1] with s hs
      have s0 : 0 < s := one_pos.trans_le hs
      have p1 := Real.rpow_pos_of_pos s0 (l + n)
      have p2 := Real.exp_pos (-(5 / 2) * s)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos p1, abs_of_pos p2]
      have := mul_le_mul_of_nonneg_left (chE_bdd hv A hs) (mul_pos p1 p2).le
      linarith
    have c := (hl.const_mul (dD : ℝ)).sub b
    simp only [mul_zero, sub_zero] at c
    refine c.congr fun s => ?_
    rw [hE]
    ring
  have fin := lead_le (m := m) km (Nat.cast_nonneg _) dE bρ lE s hs
  have s0 : 0 < s := one_pos.trans_le hs
  have sk := Real.rpow_pos_of_pos s0 (l + n)
  have e1 : (dD : ℝ) * (f s / s ^ (l + n)) - chE v (4 / s - 2) 0 A = E s / s ^ (l + n) := by
    rw [hE]
    field_simp
  rw [e1, abs_div, abs_of_pos sk, div_le_iff₀ sk]
  refine fin.trans (mul_le_mul_of_nonneg_right ?_ sk.le)
  rw [tC_eq]
  have fl : r.1 * tcN m < r.1 * tcN m / 5 ^ (m + 1) * 5 ^ (m + 1) + 5 ^ (m + 1) :=
    Nat.lt_div_mul_add (by positivity)
  have fl2 : (r.1 : ℝ) * tcN m < ((r.1 * tcN m / 5 ^ (m + 1) : ℕ) : ℝ) * 5 ^ (m + 1) + 5 ^ (m + 1) := by
    exact_mod_cast fl
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  push_cast
  linarith

theorem dst_ok (hv : |v| ≤ 1) (A : List V4) {f1 : Sc} {x : ℝ} (h : f1.Is v x) (q : f1.g = true) :
    |(dD : ℝ) * x - chE v (4 / 1 - 2) 0 A| ≤ dst A f1 := by
  have a := h.w0 q
  have e : chE v (4 / 1 - 2) 0 A = ev4 v (sumW (symL A)) := by
    have h1 := symL_z (v := v) (z := 1) one_ne_zero (X := 4 / 1 - 2) (by norm_num) A
    have h2 : eL (1 : ℂ) (v : ℂ) (symL A) = ((ev4 v (sumW (symL A)) : ℝ) : ℂ) := by
      generalize symL A = l
      induction l with
      | nil => simp [eL, sumW, ev4_z]
      | cons w l ih =>
        rw [eL, ih, sumW, ev4_add, ← ev4_cast]
        push_cast
        ring
    rw [h2, one_pow, one_mul] at h1
    exact (Complex.ofReal_injective h1).symm
  have b := (size_real (x := 1) (by simp) hv).ev4 ((sumW (symL A)).add (f1.r.w0.sm (-1)))
  rw [ev4_add, ev4_sm] at b
  rw [e]
  unfold dst
  push_cast at b ⊢
  have := abs_sub_abs_le_abs_sub ((dD : ℝ) * x - ev4 v (sumW (symL A))) ((dD : ℝ) * x - ev4 v f1.r.w0)
  rw [show (dD : ℝ) * x - ev4 v (sumW (symL A)) - ((dD : ℝ) * x - ev4 v f1.r.w0) =
    -(ev4 v (sumW (symL A)) + -1 * ev4 v f1.r.w0) by ring, abs_neg] at this
  linarith

/-- **f' = s^n g − (5/2) f.** -/
theorem Fm.Is.lg (hv : |v| ≤ 1) (hp : p.At n v) {ka kb : ℕ} {A : List V4} {G : Fm} (hG : G.Is v l g)
    (hk : (ka : ℝ) * n + kb = l + n) (k0 : 0 ≤ l + n) {f1 : Sc} (h1 : f1.Is v (f 1))
    (hf : ∀ s, 1 ≤ s → HasDerivAt f (s ^ n * g s - 5 / 2 * f s) s) :
    (Fm.lg p ka kb A G f1).Is v (l + n) f := by
  obtain ⟨r, hr⟩ : ∃ r, r = resid p.R p.rate (p.k ka kb) 0 (-1) A G.r := ⟨_, rfl⟩
  have D : Fm.lg p ka kb A G f1 = mkA A (r.1 + dst A f1) (G.g && r.2 && f1.g && p.ev) := by
    rw [hr]
    rfl
  intro q
  rw [D] at q ⊢
  have q' : ((G.g = true ∧ r.2 = true) ∧ f1.g = true) ∧ p.ev = true := by simpa [mkA] using q
  obtain ⟨⟨⟨q1, q2⟩, q4⟩, q3⟩ := q'
  have q2' := q2
  rw [hr] at q2'
  obtain ⟨hA, hR⟩ := resid_len q2'
  have R0 : (0 : ℝ) < p.R := by exact_mod_cast hR
  refine mkA_is hv hA (fun _ s hs => ?_) q
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun s => (dD : ℝ) * f s - s ^ (l + n) * chE v (4 / s - 2) 0 A := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ, ρ = fun s => -(s ^ (l + n) * ((5 / 2 + (l + n) * (1 / s)) * chE v (4 / s - 2) 0 A -
    (1 / s) ^ 2 * (4 * chD v (4 / s - 2) 0 A) - (dD : ℝ) * (g s / s ^ l))) := ⟨_, rfl⟩
  have dE : ∀ s, 1 ≤ s → HasDerivAt E (-(5 / 2) * E s + ρ s) s := by
    intro s hs
    have s0 : 0 < s := one_pos.trans_le hs
    rw [hE, hρ]
    refine (((hf s hs).const_mul (dD : ℝ)).sub (sum_deriv v (l + n) A hs)).congr_deriv ?_
    have : s ^ (l + n) * (g s / s ^ l) = s ^ n * g s := by
      have := (Real.rpow_pos_of_pos s0 l).ne'
      rw [Real.rpow_add s0]
      field_simp
    linear_combination (-(dD : ℝ)) * this
  have bρ : ∀ s, 1 ≤ s → |ρ s| ≤ (r.1 : ℝ) * s ^ (l + n) := by
    intro s hs
    have s0 : 0 < s := one_pos.trans_le hs
    have h := resid_s hv hG q1 q2' hs
    rw [← hr, rate_val q3, k_val hp] at h
    rw [show ((p.R : ℝ) * (5 / 2) + (p.R * (((ka : ℕ) : ℤ) * n + ((kb : ℕ) : ℤ))) * (1 / s)) * chE v (4 / s - 2) 0 A +
      p.R * (((0 : ℤ) : ℝ) * (1 / s) + ((-1 : ℤ) : ℝ) * (1 / s) ^ 2) * (4 * chD v (4 / s - 2) 0 A) -
        p.R * ((dD : ℝ) * (g s / s ^ l)) = p.R * ((5 / 2 + (l + n) * (1 / s)) * chE v (4 / s - 2) 0 A -
    (1 / s) ^ 2 * (4 * chD v (4 / s - 2) 0 A) - (dD : ℝ) * (g s / s ^ l)) by
        rw [← hk]
        push_cast
        ring, abs_mul, abs_of_pos R0] at h
    have h' := le_of_mul_le_mul_left h R0
    rw [hρ]
    show |-(s ^ (l + n) * _)| ≤ _
    rw [abs_neg, abs_mul, abs_of_pos (Real.rpow_pos_of_pos s0 _), mul_comm]
    exact mul_le_mul_of_nonneg_right h' (Real.rpow_pos_of_pos s0 _).le
  have st : |E 1| ≤ dst A f1 := by
    rw [hE]
    show |(dD : ℝ) * f 1 - (1 : ℝ) ^ (l + n) * chE v (4 / 1 - 2) 0 A| ≤ _
    rw [Real.one_rpow, one_mul]
    exact dst_ok hv A h1 q4
  have fin := lag_le k0 (Nat.cast_nonneg _) st dE bρ s hs
  have s0 : 0 < s := one_pos.trans_le hs
  have sk := Real.rpow_pos_of_pos s0 (l + n)
  have e1 : (dD : ℝ) * (f s / s ^ (l + n)) - chE v (4 / s - 2) 0 A = E s / s ^ (l + n) := by
    rw [hE]
    field_simp
  rw [e1, abs_div, abs_of_pos sk, div_le_iff₀ sk]
  push_cast
  exact fin

/-- **f' = s^n g.** -/
theorem Fm.Is.pr (hv : |v| ≤ 1) (hn : 0 < n) (hp : p.At n v) {ka kb : ℕ} {A : List V4} {G : Fm} (hG : G.Is v l g)
    (hk : (ka : ℝ) * n + kb = l + n + 1) {f1 : Sc} (h1 : f1.Is v (f 1))
    (hf : ∀ s, 1 ≤ s → HasDerivAt f (s ^ n * g s) s) :
    (Fm.pr p ka kb A G f1).Is v (l + n + 1) f := by
  obtain ⟨r, hr⟩ : ∃ r, r = resid p.R (p.k ka kb) ⟨0, 0⟩ (-1) 0 A G.r := ⟨_, rfl⟩
  have D : Fm.pr p ka kb A G f1 = mkA A (r.1 + dst A f1) (G.g && r.2 && f1.g && Nat.blt 0 kb) := by
    rw [hr]
    rfl
  intro q
  rw [D] at q ⊢
  have q' : ((G.g = true ∧ r.2 = true) ∧ f1.g = true) ∧ 0 < kb := by simpa [mkA, Nat.blt_eq] using q
  obtain ⟨⟨⟨q1, q2⟩, q4⟩, q3⟩ := q'
  have q2' := q2
  rw [hr] at q2'
  obtain ⟨hA, hR⟩ := resid_len q2'
  have R0 : (0 : ℝ) < p.R := by exact_mod_cast hR
  have k1 : 1 ≤ l + n + 1 := by
    rw [← hk]
    have : (1 : ℝ) ≤ kb := by exact_mod_cast q3
    have : 0 ≤ (ka : ℝ) * n := by positivity
    linarith
  refine mkA_is hv hA (fun _ s hs => ?_) q
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun s => (dD : ℝ) * f s - s ^ (l + n + 1) * chE v (4 / s - 2) 0 A := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ, ρ = fun s => -(s ^ (l + n) * ((l + n + 1) * chE v (4 / s - 2) 0 A -
    (1 / s) * (4 * chD v (4 / s - 2) 0 A) - (dD : ℝ) * (g s / s ^ l))) := ⟨_, rfl⟩
  have dE : ∀ s, 1 ≤ s → HasDerivAt E (ρ s) s := by
    intro s hs
    have s0 : 0 < s := one_pos.trans_le hs
    rw [hE, hρ]
    refine (((hf s hs).const_mul (dD : ℝ)).sub (sum_deriv v (l + n + 1) A hs)).congr_deriv ?_
    have : s ^ (l + n) * (g s / s ^ l) = s ^ n * g s := by
      have := (Real.rpow_pos_of_pos s0 l).ne'
      rw [Real.rpow_add s0]
      field_simp
    have t : s ^ (l + n + 1) = s ^ (l + n) * s := by rw [Real.rpow_add_one s0.ne']
    have u : s * (1 / s) = 1 := mul_one_div_cancel s0.ne'
    rw [t]
    linear_combination (-(dD : ℝ)) * this + (-(s ^ (l + n) * (l + n + 1) * chE v (4 / s - 2) 0 A) +
      s ^ (l + n) * (1 / s) * (4 * chD v (4 / s - 2) 0 A)) * u
  have bρ : ∀ s, 1 ≤ s → |ρ s| ≤ (r.1 : ℝ) * s ^ (l + n + 1 - 1) := by
    intro s hs
    have s0 : 0 < s := one_pos.trans_le hs
    have h := resid_s hv hG q1 q2' hs
    rw [← hr, k_val hp] at h
    rw [show ((p.R : ℝ) * (((ka : ℕ) : ℤ) * n + ((kb : ℕ) : ℤ)) + Af.val ⟨0, 0⟩ v * (1 / s)) * chE v (4 / s - 2) 0 A +
      p.R * (((-1 : ℤ) : ℝ) * (1 / s) + ((0 : ℤ) : ℝ) * (1 / s) ^ 2) * (4 * chD v (4 / s - 2) 0 A) -
        p.R * ((dD : ℝ) * (g s / s ^ l)) = p.R * ((l + n + 1) * chE v (4 / s - 2) 0 A -
    (1 / s) * (4 * chD v (4 / s - 2) 0 A) - (dD : ℝ) * (g s / s ^ l)) by
        rw [← hk]
        unfold Af.val
        push_cast
        ring, abs_mul, abs_of_pos R0] at h
    have h' := le_of_mul_le_mul_left h R0
    rw [hρ, add_sub_cancel_right]
    show |-(s ^ (l + n) * _)| ≤ _
    rw [abs_neg, abs_mul, abs_of_pos (Real.rpow_pos_of_pos s0 _), mul_comm]
    exact mul_le_mul_of_nonneg_right h' (Real.rpow_pos_of_pos s0 _).le
  have st : |E 1| ≤ dst A f1 := by
    rw [hE]
    show |(dD : ℝ) * f 1 - (1 : ℝ) ^ (l + n + 1) * chE v (4 / 1 - 2) 0 A| ≤ _
    rw [Real.one_rpow, one_mul]
    exact dst_ok hv A h1 q4
  have fin := prim_le k1 (Nat.cast_nonneg _) st dE bρ s hs
  have s0 : 0 < s := one_pos.trans_le hs
  have sk := Real.rpow_pos_of_pos s0 (l + n + 1)
  have e1 : (dD : ℝ) * (f s / s ^ (l + n + 1)) - chE v (4 / s - 2) 0 A = E s / s ^ (l + n + 1) := by
    rw [hE]
    field_simp
  rw [e1, abs_div, abs_of_pos sk, div_le_iff₀ sk]
  push_cast
  exact fin

/-! ### Integrals from 1 to ∞ -/

/-- The integrand is integrable. -/
theorem far_int (hv : |v| ≤ 1) {G : Fm} (hG : G.Is v l g) (hg : Continuous g) (q : G.g = true) {σ : ℝ}
    (h0 : 0 ≤ σ) : IntegrableOn (fun s : ℝ => s ^ (-σ - 2) * (g s / s ^ l)) (Ioi 1) := by
  have b : ∀ s : ℝ, 1 ≤ s → |g s / s ^ l| ≤ ((G.r.n : ℝ) + G.r.e) / dD := by
    intro s hs
    obtain ⟨z, hz, hX⟩ := circle hs
    have := (hG q s hs z hz hX).size (size_cx hz hv)
    rw [norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos d_pos] at this
    rw [le_div_iff₀ d_pos, mul_comm]
    exact this
  have i := (integrableOn_Ioi_rpow_of_lt (a := -σ - 2) (by linarith) one_pos).const_mul (((G.r.n : ℝ) + G.r.e) / dD)
  refine Integrable.mono' i ?_ ?_
  · have c : ContinuousOn (fun s : ℝ => s ^ (-σ - 2) * (g s / s ^ l)) (Ioi 1) := by
      intro s hs
      have s0 : (0 : ℝ) < s := one_pos.trans hs
      exact ((Real.continuousAt_rpow_const _ _ (Or.inl s0.ne')).mul (hg.continuousAt.div
        (Real.continuousAt_rpow_const _ _ (Or.inl s0.ne')) (Real.rpow_pos_of_pos s0 _).ne')).continuousWithinAt
    exact c.aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
    have s1 : (1 : ℝ) < s := hs
    have s0 : (0 : ℝ) < s := one_pos.trans s1
    have p1 := Real.rpow_pos_of_pos s0 (-σ - 2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos p1, mul_comm]
    exact mul_le_mul_of_nonneg_right (b s s1.le) p1.le

theorem Fm.Is.int (hv : |v| ≤ 1) (hn : 0 < n) (hp : p.At n v) {ka kb : ℕ} {A : List V4} {G : Fm}
    (hG : G.Is v l g) (hg : Continuous g) :
    (Fm.int p ka kb A G).Is v (∫ s in Ioi (1 : ℝ), s ^ (-((ka : ℝ) * n + kb) - 2) * (g s / s ^ l)) := by
  obtain ⟨r, hr⟩ : ∃ r, r = resid p.R (p.k ka (kb + 1)) ⟨0, 0⟩ 1 0 A G.r := ⟨_, rfl⟩
  have D : Fm.int p ka kb A G = ⟨row1 (sumW (symL A)) r.1, G.g && r.2⟩ := by
    rw [hr]
    rfl
  rw [D]
  intro q
  have q' : G.g = true ∧ r.2 = true := by simpa using q
  obtain ⟨q1, q2⟩ := q'
  have q2' := q2
  rw [hr] at q2'
  obtain ⟨hA, hR⟩ := resid_len q2'
  have R0 : (0 : ℝ) < p.R := by exact_mod_cast hR
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (ka : ℝ) * n + kb := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := by
    rw [hσ]
    positivity
  rw [← hσ]
  have I := far_int hv hG hg q1 σ0
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ, ρ = fun s => (σ + 1) * chE v (4 / s - 2) 0 A +
    (1 / s) * (4 * chD v (4 / s - 2) 0 A) - (dD : ℝ) * (g s / s ^ l) := ⟨_, rfl⟩
  have bρ : ∀ s, 1 ≤ s → |ρ s| ≤ r.1 := by
    intro s hs
    have h := resid_s hv hG q1 q2' hs
    rw [← hr, k_val hp] at h
    rw [show ((p.R : ℝ) * (((ka : ℕ) : ℤ) * n + (((kb : ℕ) : ℤ) + 1 : ℤ)) + Af.val ⟨0, 0⟩ v * (1 / s)) * chE v (4 / s - 2) 0 A +
      p.R * (((1 : ℤ) : ℝ) * (1 / s) + ((0 : ℤ) : ℝ) * (1 / s) ^ 2) * (4 * chD v (4 / s - 2) 0 A) -
        p.R * ((dD : ℝ) * (g s / s ^ l)) = p.R * ((σ + 1) * chE v (4 / s - 2) 0 A +
    (1 / s) * (4 * chD v (4 / s - 2) 0 A) - (dD : ℝ) * (g s / s ^ l)) by
        rw [hσ]
        unfold Af.val
        push_cast
        ring, abs_mul, abs_of_pos R0] at h
    rw [hρ]
    exact le_of_mul_le_mul_left h R0
  -- the antiderivative
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun s => s ^ (-σ - 2) * (ρ s + (dD : ℝ) * (g s / s ^ l)) := ⟨_, rfl⟩
  have dW : ∀ s, 1 ≤ s → HasDerivAt (fun s => -(s ^ (-σ - 1) * chE v (4 / s - 2) 0 A)) (w s) s := by
    intro s hs
    have s0 : 0 < s := one_pos.trans_le hs
    refine (sum_deriv v (-σ - 1) A hs).neg.congr_deriv ?_
    rw [hw, hρ]
    have : s ^ (-σ - 2) = s ^ (-σ - 1) * (1 / s) := by
      rw [show -σ - 2 = -σ - 1 - 1 by ring, Real.rpow_sub_one s0.ne']
      ring
    show _ = s ^ (-σ - 2) * _
    rw [this]
    ring
  have p2 : IntegrableOn (fun s : ℝ => s ^ (-σ - 2)) (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have cρ : ContinuousOn (fun s : ℝ => s ^ (-σ - 2) * ρ s) (Ioi 1) := by
    intro s hs
    have s0 : (0 : ℝ) < s := one_pos.trans hs
    have c4 : ContinuousAt (fun s : ℝ => 4 / s - 2) s := (continuousAt_const.div continuousAt_id s0.ne').sub continuousAt_const
    have cE : ∀ (l : List V4) (k : ℕ), Continuous fun X => chE v X k l := fun l k =>
      continuous_iff_continuousAt.2 fun X => (chE_deriv v X l k).continuousAt
    have cS : ∀ m : ℕ, (Continuous fun X => ss X m) ∧ Continuous fun X => ss X (m + 1) := by
      intro m
      induction m with
      | zero => exact ⟨by simpa [ss] using continuous_const, by simpa [ss] using continuous_const⟩
      | succ m ih => exact ⟨ih.2, (continuous_id.mul ih.2).sub ih.1⟩
    have cD : ∀ (l : List V4) (k : ℕ), Continuous fun X => chD v X k l := by
      intro l
      induction l with
      | nil => intro k; simpa [chD] using continuous_const
      | cons a l ih => intro k; exact (continuous_const.mul (continuous_const.mul (cS k).1)).add (ih _)
    rw [hρ]
    refine ((Real.continuousAt_rpow_const _ _ (Or.inl s0.ne')).mul ((((continuousAt_const.mul
      (((cE A 0).continuousAt).comp (f := fun s : ℝ => 4 / s - 2) c4)).add ((continuousAt_const.div continuousAt_id s0.ne').mul
        (continuousAt_const.mul (((cD A 0).continuousAt).comp (f := fun s : ℝ => 4 / s - 2) c4)))).sub (continuousAt_const.mul (hg.continuousAt.div
          (Real.continuousAt_rpow_const _ _ (Or.inl s0.ne')) (Real.rpow_pos_of_pos s0 _).ne'))))).continuousWithinAt
  have Iρ : IntegrableOn (fun s : ℝ => s ^ (-σ - 2) * ρ s) (Ioi 1) := by
    refine Integrable.mono' (p2.const_mul (r.1 : ℝ)) (cρ.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_
    have s1 : (1 : ℝ) < s := hs
    have pp := Real.rpow_pos_of_pos (one_pos.trans s1) (-σ - 2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos pp, mul_comm]
    exact mul_le_mul_of_nonneg_right (bρ s s1.le) pp.le
  have we : w = fun s => s ^ (-σ - 2) * ρ s + (dD : ℝ) * (s ^ (-σ - 2) * (g s / s ^ l)) := by
    rw [hw]
    funext s
    ring
  have Iw : IntegrableOn w (Ioi 1) := by
    rw [we]
    exact Iρ.add (I.const_mul _)
  have lim : Tendsto (fun s => -(s ^ (-σ - 1) * chE v (4 / s - 2) 0 A)) atTop (𝓝 0) := by
    have a := (tendsto_rpow_neg_atTop (y := σ + 1) (by linarith)).const_mul (nL (symL A) : ℝ)
    rw [mul_zero] at a
    refine squeeze_zero_norm' ?_ a
    filter_upwards [eventually_ge_atTop 1] with s hs
    have pp := Real.rpow_pos_of_pos (one_pos.trans_le hs) (-σ - 1)
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos pp, show -(σ + 1) = -σ - 1 by ring, mul_comm]
    exact mul_le_mul_of_nonneg_right (chE_bdd hv A hs) pp.le
  have F := integral_Ioi_of_hasDerivAt_of_tendsto (a := (1 : ℝ)) (dW 1 le_rfl).continuousAt.continuousWithinAt
    (fun s hs => dW s (le_of_lt hs)) Iw lim
  rw [we, integral_add Iρ (I.const_mul _), integral_const_mul, Real.one_rpow, one_mul, zero_sub, neg_neg] at F
  have small : |∫ s in Ioi (1 : ℝ), s ^ (-σ - 2) * ρ s| ≤ r.1 := by
    have h := norm_integral_le_of_norm_le (p2.const_mul (r.1 : ℝ)) (f := fun s : ℝ => s ^ (-σ - 2) * ρ s)
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
        have s1 : (1 : ℝ) < s := hs
        have pp := Real.rpow_pos_of_pos (one_pos.trans s1) (-σ - 2)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos pp, mul_comm]
        exact mul_le_mul_of_nonneg_right (bρ s s1.le) pp.le)
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow] at h
    refine h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) ?_)
    rw [show -σ - 2 + 1 = -(σ + 1) by ring, div_neg, neg_div, neg_neg, div_le_one (by linarith)]
    linarith
  refine has_one ?_
  have e : chE v (4 / 1 - 2) 0 A = ev4 v (sumW (symL A)) := by
    have h := dst_ok hv A (f1 := Sc.of (sumW (symL A)) 0) (x := ev4 v (sumW (symL A)) / dD)
      (Sc.is_of (by
        rw [mul_div_cancel₀ _ d_pos.ne']
        simp)) rfl
    have d0 : dst A (Sc.of (sumW (symL A)) 0) = 0 := by
      simp [dst, Sc.of, row1, Row.w0, V4.add, V4.sm, V4.n]
    rw [d0, mul_div_cancel₀ _ d_pos.ne', Nat.cast_zero] at h
    have := abs_nonpos_iff.1 h
    linarith
  rw [← e, ← F, show (dD : ℝ) * (∫ s in Ioi (1 : ℝ), s ^ (-σ - 2) * (g s / s ^ l)) -
    ((∫ s in Ioi (1 : ℝ), s ^ (-σ - 2) * ρ s) + (dD : ℝ) * ∫ s in Ioi (1 : ℝ), s ^ (-σ - 2) * (g s / s ^ l)) =
      -∫ s in Ioi (1 : ℝ), s ^ (-σ - 2) * ρ s by ring, abs_neg]
  exact small

end FHTZeros.TM
