import FHTZeros.Scalar

/-!
# Chebyshev sums as Laurent polynomials

With X = z + 1/z the polynomials C_m(X) = z^m + z^(−m) are the Chebyshev polynomials in the
normalization on [−2, 2]. `chE` is a sum Σ a_m C_m(X). Here: its Laurent form `symL`, the Laurent
form `derL` of the derivative, and the size of the remainder of a differential equation.
-/

namespace FHTZeros.TM
set_option linter.unusedVariables false

/-- z^m + z^(−m) as function of X. -/
def cc (X : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => X
  | m + 2 => X * cc X (m + 1) - cc X m

/-- (z^m − z^(−m))/(z − 1/z) as function of X. -/
def ss (X : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | m + 2 => X * ss X (m + 1) - ss X m

theorem cc_ss (X : ℝ) : ∀ m : ℕ, cc X (m + 1) = ss X (m + 2) - ss X m
  | 0 => by simp [cc, ss]
  | 1 => by
      simp only [cc, ss]
      ring
  | m + 2 => by
      have a := cc_ss X m
      have b := cc_ss X (m + 1)
      have e1 : cc X (m + 2 + 1) = X * cc X (m + 1 + 1) - cc X (m + 1) := rfl
      have e2 : ss X (m + 2 + 2) = X * ss X (m + 1 + 2) - ss X (m + 2) := rfl
      have e3 : ss X (m + 2) = X * ss X (m + 1) - ss X m := rfl
      rw [e1, e2, b, a]
      linear_combination e3

theorem cc_deriv (X : ℝ) : ∀ m : ℕ, HasDerivAt (fun X => cc X m) (m * ss X m) X ∧
    HasDerivAt (fun X => cc X (m + 1)) ((m + 1 : ℕ) * ss X (m + 1)) X
  | 0 => by
      constructor
      · simpa [cc] using hasDerivAt_const X (2 : ℝ)
      · simpa [cc, ss] using hasDerivAt_id' X
  | m + 1 => by
      obtain ⟨a, b⟩ := cc_deriv X m
      refine ⟨b, ?_⟩
      have h := ((hasDerivAt_id X).mul b).sub a
      have k := cc_ss X m
      refine HasDerivAt.congr_deriv (f := fun X => cc X (m + 1 + 1)) h ?_
      simp only [id, one_mul]
      rw [k, ss]
      push_cast
      ring

variable {v : ℝ}

/-- Σ_i a_i C_{k+i}(X) -/
def chE (v X : ℝ) : ℕ → List V4 → ℝ
  | _, [] => 0
  | k, a :: l => ev4 v a * cc X k + chE v X (k + 1) l

/-- its derivative -/
def chD (v X : ℝ) : ℕ → List V4 → ℝ
  | _, [] => 0
  | k, a :: l => ev4 v a * (k * ss X k) + chD v X (k + 1) l

theorem chE_deriv (v X : ℝ) : ∀ (l : List V4) (k : ℕ),
    HasDerivAt (fun X => chE v X k l) (chD v X k l) X
  | [], k => hasDerivAt_const X (0 : ℝ)
  | a :: l, k => ((cc_deriv X k).1.const_mul (ev4 v a)).add (chE_deriv v X l (k + 1))

/-! ### Laurent form -/

theorem cc_z {z : ℂ} (z0 : z ≠ 0) {X : ℝ} (hX : (X : ℂ) = z + z⁻¹) :
    ∀ m : ℕ, ((cc X m : ℝ) : ℂ) = z ^ m + z⁻¹ ^ m
  | 0 => by norm_num [cc]
  | 1 => by simp [cc, hX]
  | m + 2 => by
      have a := cc_z z0 hX m
      have b := cc_z z0 hX (m + 1)
      rw [cc]
      push_cast
      rw [a, b, hX]
      have : z * z⁻¹ = 1 := mul_inv_cancel₀ z0
      linear_combination (z ^ m + z⁻¹ ^ m) * this

theorem ev4_cast (v : ℝ) (w : V4) : ((ev4 v w : ℝ) : ℂ) = ev4 (v : ℂ) w := by
  unfold ev4
  push_cast
  ring

theorem chE_z {z : ℂ} (z0 : z ≠ 0) {X : ℝ} (hX : (X : ℂ) = z + z⁻¹) : ∀ (l : List V4) (k : ℕ),
    ((chE v X k l : ℝ) : ℂ) = z ^ k * eL z (v : ℂ) l + z⁻¹ ^ k * eL z⁻¹ (v : ℂ) l
  | [], k => by simp [chE, eL]
  | a :: l, k => by
      rw [chE, eL, eL]
      push_cast
      rw [chE_z z0 hX l (k + 1), cc_z z0 hX, ev4_cast]
      ring

theorem eL_append {A : Type*} [CommRing A] (x v : A) : ∀ k l : List V4,
    eL x v (k ++ l) = eL x v k + x ^ k.length * eL x v l
  | [], l => by simp [eL]
  | a :: k, l => by
      rw [List.cons_append, eL, eL_append x v k l, eL, List.length_cons]
      ring

theorem eL_reverse {z : ℂ} (z0 : z ≠ 0) (v : ℂ) : ∀ l : List V4,
    eL z v l.reverse = z ^ l.length * (z⁻¹ * eL z⁻¹ v l)
  | [] => by simp [eL]
  | a :: l => by
      rw [List.reverse_cons, eL_append, eL_reverse z0 v l, List.length_reverse, List.length_cons]
      simp only [eL]
      have : z * z⁻¹ = 1 := mul_inv_cancel₀ z0
      linear_combination (-(z ^ l.length * ev4 v a) - z ^ l.length * z⁻¹ * eL z⁻¹ v l) * this

theorem symL_z {z : ℂ} (z0 : z ≠ 0) {X : ℝ} (hX : (X : ℂ) = z + z⁻¹) : ∀ (A : List V4),
    eL z (v : ℂ) (symL A) = z ^ (A.length - 1) * (chE v X 0 A : ℝ)
  | [] => by simp [symL, eL, chE]
  | a :: l => by
      rw [chE_z z0 hX, symL, eL_append, eL_reverse z0, List.length_reverse]
      simp only [eL, ev4_sm, List.length_cons, Nat.add_sub_cancel, pow_zero, one_mul]
      push_cast
      ring

theorem halfL_z {z : ℂ} (z0 : z ≠ 0) {X : ℝ} (hX : (X : ℂ) = z + z⁻¹) : ∀ (A : List V4),
    eL z (v : ℂ) (halfL A) = z ^ (A.length - 1) * ((chE v X 0 A - ev4 v (A.getD 0 V4.z) : ℝ) : ℂ)
  | [] => by simp [halfL, eL, chE, ev4, V4.z]
  | a :: l => by
      rw [Complex.ofReal_sub, chE_z z0 hX, halfL, eL_append, eL_reverse z0, List.length_reverse]
      simp only [eL, List.length_cons, Nat.add_sub_cancel, pow_zero, one_mul, List.getD_cons_zero, ev4_cast]
      ring

/-! ### The derivative -/

theorem ev4_z (v : ℝ) : ev4 v V4.z = 0 := by simp [ev4, V4.z]

theorem dS_cons (v : ℝ) (k : ℕ) (a : V4) (l : List V4) : ∃ b : V4, dS k (a :: l) = b :: dS (k + 1) l ∧
    ev4 v b = k * ev4 v a + ev4 v ((dS (k + 1) l).getD 1 V4.z) := by
  rw [dS]
  rcases dS (k + 1) l with _ | ⟨x, _ | ⟨y, t⟩⟩
  · exact ⟨_, rfl, by simp [ev4_sm, ev4_z]⟩
  · exact ⟨_, rfl, by simp [ev4_sm, ev4_z]⟩
  · exact ⟨_, rfl, by simp [ev4_sm, ev4_add]⟩

theorem dS_len : ∀ (l : List V4) (k : ℕ), (dS k l).length = l.length
  | [], _ => rfl
  | a :: l, k => by
      obtain ⟨b, h, _⟩ := dS_cons 0 k a l
      rw [h, List.length_cons, dS_len l (k + 1), List.length_cons]

theorem dS_two (v X : ℝ) : ∀ (l : List V4) (j : ℕ), chD v X (j + 2) l = chE v X (j + 1) (dS (j + 2) l) +
    ev4 v ((dS (j + 2) l).getD 0 V4.z) * ss X j + ev4 v ((dS (j + 2) l).getD 1 V4.z) * ss X (j + 1)
  | [], j => by simp [chD, dS, chE, ev4_z]
  | a :: l, j => by
      have ih := dS_two v X l (j + 1)
      obtain ⟨b, h, e⟩ := dS_cons v (j + 2) a l
      rw [h, chD, ih, chE]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [cc_ss, e, show j + 1 + 2 = j + 2 + 1 by ring]
      push_cast
      ring

theorem dS_one (v X : ℝ) : ∀ l : List V4, chD v X 1 l = chE v X 0 (dS 1 l) - ev4 v ((dS 1 l).getD 0 V4.z)
  | [] => by simp [chD, dS, chE, ev4_z]
  | a :: l => by
      have ih := dS_two v X l 0
      obtain ⟨b, h, e⟩ := dS_cons v 1 a l
      rw [h, chD, chE]
      simp only [List.getD_cons_zero, _root_.zero_add] at ih ⊢
      rw [ih, e]
      simp only [cc, ss]
      push_cast
      ring

theorem chE_snoc (v X : ℝ) : ∀ (l : List V4) (k : ℕ), chE v X k (l ++ [V4.z]) = chE v X k l
  | [], k => by simp [chE, ev4_z]
  | a :: l, k => by rw [List.cons_append, chE, chE_snoc v X l, chE]

theorem getD_snoc (l : List V4) : (l ++ [V4.z]).getD 0 V4.z = l.getD 0 V4.z := by
  cases l <;> simp

theorem derL_z {z : ℂ} (z0 : z ≠ 0) {X : ℝ} (hX : (X : ℂ) = z + z⁻¹) : ∀ (A : List V4),
    eL z (v : ℂ) (derL A) = z ^ (A.length - 1) * (chD v X 0 A : ℝ)
  | [] => by simp [derL, dS, halfL, eL, chD, ev4, V4.z]
  | a :: l => by
      unfold derL
      rw [halfL_z z0 hX, chE_snoc, getD_snoc, List.tail_cons, ← dS_one, chD]
      simp [dS_len]

theorem symL_len : ∀ A : List V4, A ≠ [] → (symL A).length = 2 * A.length - 1
  | [], h => absurd rfl h
  | a :: l, _ => by
      simp only [symL, List.length_append, List.length_reverse, List.length_cons]
      omega

theorem halfL_len : ∀ A : List V4, A ≠ [] → (halfL A).length = 2 * A.length - 1
  | [], h => absurd rfl h
  | a :: l, _ => by
      simp only [halfL, List.length_append, List.length_reverse, List.length_cons]
      omega

theorem derL_len (A : List V4) (h : A ≠ []) : (derL A).length = 2 * A.length - 1 := by
  unfold derL
  rw [halfL_len _ (by simp)]
  simp only [List.length_append, dS_len, List.length_tail, List.length_cons, List.length_nil]
  have := List.length_pos_iff.2 h
  omega

/-! ### The sum of the digits -/

theorem nr_ok (M : ℕ) (l : List V7) (N : ℕ) (hl : l.length ≤ M) (hn : nL7 l < hH)
    (hN : (N : ℤ) = eL7 (bB7 : ℤ) (bB : ℤ) l + (off M : ℕ)) : nr M N = nL7 l := by
  have bh : bB = 2 * hH := by exact_mod_cast bB_eq
  have h4 : 4 ≤ hH := by unfold hH; norm_num
  have lt : N < 2 ^ sM M := by
    rw [← bB7_two]
    have := off_lt M l hl hn
    rw [← hN] at this
    exact_mod_cast this
  have one : Nat.mul (Nat.add m4 m3) (onM M) = vc (7 * M) fun _ => 1 := by
    refine on_vc _ (fun _ => 1) (fun _ => rfl) ?_ M
    show m4 + m3 = _
    unfold m4 m3
    ring
  have key : ∀ i < 7 * M, ((dgn l i : ℕ) : ℤ) - hH * ((1 : ℕ) : ℤ) = dig l i := fun i hi => by
    rw [(dgn_eq hl hn hi).1]
    push_cast
    ring
  have sm : ∑ i ∈ Finset.range (7 * M), (((dgn l i : ℕ) : ℤ) - hH * ((1 : ℕ) : ℤ)).natAbs = nL7 l := by
    rw [← dig_n7 M l hl]
    exact Finset.sum_congr rfl fun i hi => by rw [key i (Finset.mem_range.1 hi)]
  unfold nr
  rw [lo_eq, Nat.mod_eq_of_lt lt, one, T_vc hl hn hN, absS_eq hH_two bh.ge (fun _ _ => Or.inr rfl), sm]
  · intro i hi
    have := (dgn_eq hl hn hi).2
    omega
  · rw [sm]
    omega

section
variable {A : Type*} [CommRing A] {x w : A} {N : A → ℝ}

theorem Size.ev7 (s : Size x w N) (h : V7) : N (TM.ev7 w h) ≤ (h.n : ℝ) := by
  have k : ∀ (z : ℤ) (y : A) (q : ℝ), N y ≤ q → N ((z : A) + w * y) ≤ |(z : ℝ)| + q :=
    fun z y q hy => (s.add _ _).trans (add_le_add (s.int z) ((s.vm y).trans hy))
  refine (k _ _ _ (k _ _ _ (k _ _ _ (k _ _ _ (k _ _ _ (k _ _ _ (s.int h.g))))))).trans (le_of_eq ?_)
  unfold V7.n
  push_cast [Nat.cast_natAbs]
  ring

theorem Size.eL7 (s : Size x w N) : ∀ l : List V7, N (TM.eL7 x w l) ≤ (nL7 l : ℝ)
  | [] => by simp [TM.eL7, nL7, s.zero]
  | h :: l => by
      have i := s.eL7 l
      have a := s.add (TM.ev7 w h) (x * TM.eL7 x w l)
      have b := s.xm (TM.eL7 x w l)
      have c := s.ev7 h
      simp only [TM.eL7, nL7, List.map_cons, List.sum_cons] at *
      rw [Nat.cast_add]
      linarith

/-- The size of an exact row, from its packed form. -/
theorem Rep.nr (s : Size x w N) {M b : ℕ} {P : ℤ} {p : A} (h : Rep x w M b P p) (hb : b < hH) :
    N p ≤ (TM.nr M (P + (off M : ℕ)).toNat : ℕ) := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  have hl := h2.trans_lt hb
  have o := off_nn M l h1 hl
  rw [nr_ok M l _ h1 hl (by rw [h3, Int.toNat_of_nonneg o]), ← h4]
  exact s.eL7 l

/-- A product of two lists of words. -/
theorem Rep.lists {M M' : ℕ} (k l : List V4) (h : k.length ≤ M + 1) (h' : l.length ≤ M' + 1) :
    Rep x w (M + M' + 1) (nL k * nL l) (pkL k * pkL l) (eL x w k * eL x w l) :=
  ⟨cvL k l, len_cv' _ _ _ _ h h', nL7_cv _ _, by rw [pkL_ev, pkL_ev, eL7_cv], eL7_cv x w _ _⟩
end

theorem size_cx {z : ℂ} (hz : ‖z‖ = 1) (hv : |v| ≤ 1) : Size z (v : ℂ) (fun a => ‖a‖) :=
  ⟨norm_add_le, norm_mul_le, norm_nonneg, fun k => by
    rw [Complex.norm_intCast], hz.le, by
    rwa [Complex.norm_real, Real.norm_eq_abs], fun a => by
    rw [norm_mul, Complex.norm_natCast]⟩

/-! ### The remainder of a differential equation -/

noncomputable def Af.val (q : Af) (v : ℝ) : ℝ := q.a + q.b * v

/-- **What `resid` says.** u = (2 + X)/4. -/
theorem resid_ok (hv : |v| ≤ 1) {R : ℕ} {al be : Af} {b1 b2 : ℤ} {A : List V4} {G : Row} {z : ℂ}
    (hz : ‖z‖ = 1) {X : ℝ} (hX : (X : ℂ) = z + z⁻¹) {g : ℝ}
    (hG : G.Has z (v : ℂ) (fun a => ‖a‖) (2 * nN - 1) (z ^ (nN - 1) * (g : ℂ)))
    (ok : (resid R al be b1 b2 A G).2 = true) {u : ℝ} (hu : 4 * u = 2 + X) :
    |(al.val v + be.val v * u) * chE v X 0 A + R * (b1 * u + b2 * u ^ 2) * (4 * chD v X 0 A) - R * g| ≤
      (R : ℝ) * (((resid R al be b1 b2 A G).1 : ℕ) : ℝ) := by
  have ok' : (16 * (al.n + be.n) * nL (symL A) + 64 * R * (b1.natAbs + b2.natAbs) * nL (derL A) +
      16 * R * G.n < hH ∧ A.length = nN) ∧ 0 < R := by
    have a := Bool.and_eq_true_iff.1 ok
    have b := Bool.and_eq_true_iff.1 a.1
    exact ⟨⟨Nat.le_of_ble_eq_true b.1, Nat.eq_of_beq_eq_true b.2⟩, Nat.le_of_ble_eq_true a.2⟩
  obtain ⟨⟨o1, o2⟩, o3⟩ := ok'
  have z0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  have R0 : (0 : ℝ) < R := by exact_mod_cast o3
  have A0 : A ≠ [] := by
    intro h
    rw [h] at o2
    exact absurd o2 (by unfold nN; decide)
  have s := size_cx hz hv
  have F := symL_z (v := v) z0 hX A
  have F' := derL_z (v := v) z0 hX A
  have l1 := symL_len A A0
  have l2 := derL_len A A0
  rw [o2] at F F' l1 l2
  have nn : nN = 40 := rfl
  -- the three multipliers
  obtain ⟨m1, hm1⟩ : ∃ m : List V4, m = [V4.z, ⟨4 * be.a, 4 * be.b, 0, 0⟩,
    ⟨8 * be.a + 16 * al.a, 8 * be.b + 16 * al.b, 0, 0⟩, ⟨4 * be.a, 4 * be.b, 0, 0⟩] := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m : List V4, m = [⟨R * (4 * b2), 0, 0, 0⟩, ⟨R * (16 * b1 + 16 * b2), 0, 0, 0⟩,
    ⟨R * (32 * b1 + 24 * b2), 0, 0, 0⟩, ⟨R * (16 * b1 + 16 * b2), 0, 0, 0⟩, ⟨R * (4 * b2), 0, 0, 0⟩] := ⟨_, rfl⟩
  obtain ⟨m3, hm3⟩ : ∃ m : List V4, m = [V4.z, V4.z, ⟨-(16 * R), 0, 0, 0⟩] := ⟨_, rfl⟩
  have r1 := Rep.lists (x := z) (w := (v : ℂ)) (M := 3) (M' := 2 * nN - 2) m1 (symL A) (by simp [hm1]) (by omega)
  have r2 := Rep.lists (x := z) (w := (v : ℂ)) (M := 4) (M' := 2 * nN - 2) m2 (derL A) (by simp [hm2]) (by omega)
  have r3 := Rep.lists (x := z) (w := (v : ℂ)) (M := 2) (M' := 2 * nN - 2) m3 G.F (by simp [hm3])
    (by have := hG.ok.l; omega)
  have r := ((r1.mono (M' := 2 * nN + 3) (by omega) le_rfl).add (r2.mono (M' := 2 * nN + 3) (by omega) le_rfl)).add
    (r3.mono (M' := 2 * nN + 3) (by omega) le_rfl)
  have n1 : nL m1 ≤ 16 * (al.n + be.n) := by
    rw [hm1]
    simp only [nL, V4.n, V4.z, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Af.n]
    omega
  have n2 : nL m2 ≤ 64 * R * (b1.natAbs + b2.natAbs) := by
    rw [hm2]
    have hm : ∀ x : ℤ, ((R : ℤ) * x).natAbs = R * x.natAbs := fun x => by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    simp only [nL, V4.n, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hm, Int.natAbs_zero]
    have h1 : (4 * b2).natAbs = 4 * b2.natAbs := by omega
    have h2 : (16 * b1 + 16 * b2).natAbs ≤ 16 * b1.natAbs + 16 * b2.natAbs := by omega
    have h3 : (32 * b1 + 24 * b2).natAbs ≤ 32 * b1.natAbs + 24 * b2.natAbs := by omega
    nlinarith
  have n3 : nL m3 ≤ 16 * R := by
    rw [hm3]
    simp only [nL, V4.n, V4.z, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have bd : nL m1 * nL (symL A) + nL m2 * nL (derL A) + nL m3 * nL G.F < hH := by
    refine lt_of_le_of_lt ?_ o1
    exact add_le_add (add_le_add (Nat.mul_le_mul n1 le_rfl) (Nat.mul_le_mul n2 le_rfl))
      (Nat.mul_le_mul n3 hG.ok.n)
  have q := r.nr s bd
  have pk : pkL m1 * pkL (symL A) + pkL m2 * pkL (derL A) + pkL m3 * pkL G.F =
      (bB7 : ℤ) * (16 * (bB7 : ℤ) * al.pk + 4 * (1 + 2 * (bB7 : ℤ) + (bB7 : ℤ) * (bB7 : ℤ)) * be.pk) *
        pkL (symL A) + R * (1 + 2 * (bB7 : ℤ) + (bB7 : ℤ) * (bB7 : ℤ)) *
        (16 * b1 * (bB7 : ℤ) + 4 * b2 * (1 + 2 * (bB7 : ℤ) + (bB7 : ℤ) * (bB7 : ℤ))) * pkL (derL A) -
      16 * R * (bB7 : ℤ) * (bB7 : ℤ) * G.P := by
    rw [hG.ok.P, hm1, hm2, hm3]
    simp only [pkL_ev, eL, ev4, V4.z, Af.pk]
    push_cast
    ring
  rw [pk] at q
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = nr (2 * nN + 3) (((bB7 : ℤ) * (16 * (bB7 : ℤ) * al.pk +
    4 * (1 + 2 * (bB7 : ℤ) + (bB7 : ℤ) * (bB7 : ℤ)) * be.pk) *
        pkL (symL A) + R * (1 + 2 * (bB7 : ℤ) + (bB7 : ℤ) * (bB7 : ℤ)) *
        (16 * b1 * (bB7 : ℤ) + 4 * b2 * (1 + 2 * (bB7 : ℤ) + (bB7 : ℤ) * (bB7 : ℤ))) * pkL (derL A) -
      16 * R * (bB7 : ℤ) * (bB7 : ℤ) * G.P) + (off (2 * nN + 3) : ℕ)).toNat := ⟨_, rfl⟩
  have re : (resid R al be b1 b2 A G).1 = T / (16 * R) + 1 + G.e := by
    rw [hT]
    rfl
  rw [← hT] at q
  rw [re]
  -- the value of the exact row
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (al.val v + be.val v * u) * chE v X 0 A +
    R * (b1 * u + b2 * u ^ 2) * (4 * chD v X 0 A) - R * g := ⟨_, rfl⟩
  rw [← hY]
  have uz : (4 : ℂ) * (u : ℂ) * z = 1 + 2 * z + z * z := by
    have : ((4 * u : ℝ) : ℂ) = ((2 + X : ℝ) : ℂ) := by rw [hu]
    push_cast at this
    rw [this, hX]
    have h1 : z * z⁻¹ = 1 := mul_inv_cancel₀ z0
    linear_combination h1
  have val : eL z (v : ℂ) m1 * eL z (v : ℂ) (symL A) + eL z (v : ℂ) m2 * eL z (v : ℂ) (derL A) +
      eL z (v : ℂ) m3 * eL z (v : ℂ) G.F = z ^ (nN - 1) * z ^ 2 * 16 * (Y : ℂ) +
        16 * R * z ^ 2 * (z ^ (nN - 1) * (g : ℂ) - eL z (v : ℂ) G.F) := by
    rw [F, F', hm1, hm2, hm3, hY]
    simp only [eL, ev4, V4.z, Af.val]
    push_cast
    obtain ⟨E, hE⟩ : ∃ E : ℂ, E = (chE v X 0 A : ℝ) := ⟨_, rfl⟩
    obtain ⟨E', hE'⟩ : ∃ E : ℂ, E = (chD v X 0 A : ℝ) := ⟨_, rfl⟩
    obtain ⟨Z, hZ⟩ : ∃ E : ℂ, E = z ^ (nN - 1) := ⟨_, rfl⟩
    rw [← hE, ← hE', ← hZ]
    linear_combination (-(4 * z * Z * (be.a + be.b * v) * E) - 16 * R * b1 * z * Z * E' -
      4 * R * b2 * Z * E' * (4 * u * z + (1 + 2 * z + z * z))) * uz
  rw [val] at q
  have g1 := hG.h
  have t1 : ‖z ^ (nN - 1) * z ^ 2 * 16 * (Y : ℂ)‖ ≤ T + 16 * R * G.e := by
    have h1 := norm_sub_le (z ^ (nN - 1) * z ^ 2 * 16 * (Y : ℂ) +
        16 * R * z ^ 2 * (z ^ (nN - 1) * (g : ℂ) - eL z (v : ℂ) G.F))
      (16 * R * z ^ 2 * (z ^ (nN - 1) * (g : ℂ) - eL z (v : ℂ) G.F))
    rw [add_sub_cancel_right] at h1
    have h2 : ‖16 * (R : ℂ) * z ^ 2 * (z ^ (nN - 1) * (g : ℂ) - eL z (v : ℂ) G.F)‖ ≤ 16 * R * G.e := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_natCast]
      simp only [Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left g1 (by positivity)
    exact h1.trans (add_le_add q h2)
  have t2 : ‖z ^ (nN - 1) * z ^ 2 * 16 * (Y : ℂ)‖ = 16 * |Y| := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, hz, one_pow, one_pow, Complex.norm_real,
      Real.norm_eq_abs]
    simp
  rw [t2] at t1
  have fl : T < T / (16 * R) * (16 * R) + 16 * R := Nat.lt_div_mul_add (by omega)
  have fl2 : (T : ℝ) < ((T / (16 * R) : ℕ) : ℝ) * (16 * R) + 16 * R := by exact_mod_cast fl
  push_cast at fl2 ⊢
  linarith

end FHTZeros.TM
