import FHTZeros.NearModel

/-!
# Division by an affine function of ν

`rcE` R A B is the packed form of a word close to `dD` R/(A + Bν). `prS` multiplies the words of a row by such
numbers.
-/

namespace FHTZeros.TM
open Polynomial
set_option linter.unusedVariables false

variable {n v : ℝ}

/-- The word behind `rcE`. -/
def rcw (R A B : ℕ) : V4 :=
  let a0 := dD * R / A
  let a1 := a0 * B / A
  let a2 := a1 * B / A
  let a3 := a2 * B / A
  ⟨a0, -(a1 : ℤ), a2, -(a3 : ℤ)⟩

section
attribute [local irreducible] dD lB bB
theorem rcE_eq (R A B : ℕ) : (((rcE R A B).1 : ℕ) : ℤ) - ((rcE R A B).2 : ℕ) = pk4 (rcw R A B) := by
  have k : ∀ a0 a1 a2 a3 : ℕ, (((Nat.add a0 (Nat.shiftLeft a2 (Nat.mul 2 lB)) : ℕ) : ℤ) -
      ((Nat.shiftLeft (Nat.add a1 (Nat.shiftLeft a3 (Nat.mul 2 lB))) lB : ℕ) : ℤ)) =
      pk4 ⟨a0, -(a1 : ℤ), a2, -(a3 : ℤ)⟩ := by
    intro a0 a1 a2 a3
    show ((a0 + Nat.shiftLeft a2 (2 * lB) : ℕ) : ℤ) - ((Nat.shiftLeft (a1 + Nat.shiftLeft a3 (2 * lB)) lB : ℕ) : ℤ) = _
    unfold pk4
    simp only [shl_eq, pow_mul', ← bB_two]
    push_cast
    ring
  exact k (dD * R / A) (dD * R / A * B / A) (dD * R / A * B / A * B / A) (dD * R / A * B / A * B / A * B / A)

end

/-- The bounds of a quotient of natural numbers. -/
theorem dv_bd (x : ℕ) {A : ℕ} (hA : 0 < A) : 0 ≤ (x : ℝ) - A * ((x / A : ℕ) : ℝ) ∧ (x : ℝ) - A * ((x / A : ℕ) : ℝ) ≤ A := by
  have h := Nat.div_add_mod x A
  have h2 := Nat.mod_lt x hA
  have h3 : (A : ℝ) * ((x / A : ℕ) : ℝ) + ((x % A : ℕ) : ℝ) = x := by exact_mod_cast h
  have h4 : ((x % A : ℕ) : ℝ) ≤ A := by exact_mod_cast h2.le
  have h5 : (0 : ℝ) ≤ ((x % A : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith

theorem four {v : ℝ} (hv : |v| ≤ 1) {a b c d e p q : ℝ} (ha : |a| ≤ p) (hb : |b| ≤ p) (hc : |c| ≤ p) (hd : |d| ≤ p)
    (he : |e| ≤ q) : |a + v * (b + v * (c + v * (d + v * e)))| ≤ 4 * p + q := by
  have m : ∀ (x y p q : ℝ), |x| ≤ p → |y| ≤ q → |x + v * y| ≤ p + q := by
    intro x y p q hx hy
    refine (abs_add_le _ _).trans (add_le_add hx ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans hy
  refine (m _ _ _ _ ha (m _ _ _ _ hb (m _ _ _ _ hc (m _ _ _ _ hd he)))).trans (le_of_eq (by ring))

/-- (A + Bν) times the word is close to `dD` R. -/
theorem rcw_res (hv : |v| ≤ 1) (R A B : ℕ) (hA : 0 < A) :
    |(A + B * v) * ev4 v (rcw R A B) - dD * R| ≤ 4 * A + B * ((dD * R / A * B / A * B / A * B / A : ℕ) : ℝ) := by
  unfold rcw ev4
  dsimp only
  obtain ⟨a0, h0⟩ : ∃ x, x = dD * R / A := ⟨_, rfl⟩
  have e0 := dv_bd (dD * R) hA
  rw [← h0] at e0 ⊢
  obtain ⟨a1, h1⟩ : ∃ x, x = a0 * B / A := ⟨_, rfl⟩
  have e1 := dv_bd (a0 * B) hA
  rw [← h1] at e1 ⊢
  obtain ⟨a2, h2⟩ : ∃ x, x = a1 * B / A := ⟨_, rfl⟩
  have e2 := dv_bd (a1 * B) hA
  rw [← h2] at e2 ⊢
  obtain ⟨a3, h3⟩ : ∃ x, x = a2 * B / A := ⟨_, rfl⟩
  have e3 := dv_bd (a2 * B) hA
  rw [← h3] at e3 ⊢
  push_cast at e0 e1 e2 e3 ⊢
  have f := four (v := v) hv (a := A * a0 - dD * R) (b := a0 * B - A * a1) (c := A * a2 - a1 * B) (d := a2 * B - A * a3)
    (e := -(B * a3)) (p := A) (q := B * a3) (by rw [abs_le]; constructor <;> linarith [e0.1, e0.2])
    (by rw [abs_le]; constructor <;> linarith [e1.1, e1.2]) (by rw [abs_le]; constructor <;> linarith [e2.1, e2.2])
    (by rw [abs_le]; constructor <;> linarith [e3.1, e3.2]) (by rw [abs_neg, abs_of_nonneg (by positivity)])
  refine le_trans (le_of_eq ?_) f
  congr 1
  ring

/-- The error of the word. -/
theorem rcw_err (hv : |v| ≤ 1) (R A B : ℕ) (h : B < A) : |(dD : ℝ) * R / (A + B * v) - ev4 v (rcw R A B)| ≤
    (4 * A + B * ((dD * R / A * B / A * B / A * B / A : ℕ) : ℝ)) / (A - B) := by
  have hA : 0 < A := by omega
  have r := rcw_res hv R A B hA
  have d : (0 : ℝ) < A - B := by
    have : (B : ℝ) < A := by exact_mod_cast h
    linarith
  have k : (A : ℝ) - B ≤ A + B * v := by
    have := abs_le.1 hv
    nlinarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)]
  have p := d.trans_le k
  have e : (dD : ℝ) * R / (A + B * v) - ev4 v (rcw R A B) = -((A + B * v) * ev4 v (rcw R A B) - dD * R) / (A + B * v) := by
    field_simp
    ring
  rw [e, abs_div, abs_neg, abs_of_pos p]
  exact div_le_div₀ (by positivity) r d k

theorem rcw_n (R A B : ℕ) (h : B ≤ A) (hR : R ≤ A) : (rcw R A B).n ≤ 4 * dD := by
  have s : ∀ x, x * B / A ≤ x := fun x => by
    by_cases a : A = 0
    · rw [a, Nat.div_zero]
      exact Nat.zero_le _
    · exact Nat.div_le_of_le_mul (by rw [mul_comm A]; exact Nat.mul_le_mul_left _ h)
  have a0 : dD * R / A ≤ dD := by
    by_cases a : A = 0
    · rw [a, Nat.div_zero]
      exact Nat.zero_le _
    · exact Nat.div_le_of_le_mul (by rw [mul_comm A]; exact Nat.mul_le_mul_left _ hR)
  unfold rcw V4.n
  simp only [Int.natAbs_neg, Int.natAbs_natCast]
  have a1 := s (dD * R / A)
  have a2 := s (dD * R / A * B / A)
  have a3 := s (dD * R / A * B / A * B / A)
  omega

/-! ### A row -/

/-- The words w_i times the numbers `rcw` R (A + i N0) (B + i W). -/
def rcL (R N0 W : ℕ) : ℕ → ℕ → List V4 → List V7
  | _, _, [] => []
  | A, B, w :: l => w.mul (rcw R A B) :: rcL R N0 W (A + N0) (B + W) l

theorem len_rcL (R N0 W : ℕ) : ∀ (l : List V4) (A B : ℕ), (rcL R N0 W A B l).length = l.length
  | [], _, _ => rfl
  | w :: l, A, B => by simp [rcL, len_rcL R N0 W l]

theorem n_rcL (R N0 W : ℕ) : ∀ (l : List V4) (A B : ℕ), (∀ i < l.length, B + i * W ≤ A + i * N0) → R ≤ A →
    nL7 (rcL R N0 W A B l) ≤ nL l * (4 * dD)
  | [], _, _, _, _ => by simp [rcL, nL7]
  | w :: l, A, B, h, k => by
      have i := n_rcL R N0 W l (A + N0) (B + W) (fun i hi => by
        have := h (i + 1) (by simpa using hi)
        rw [add_mul, add_mul] at this
        omega) (by omega)
      have j := (V4.n_mul w (rcw R A B)).trans (Nat.mul_le_mul_left _ (rcw_n R A B (by simpa using h 0 (by simp)) k))
      simp only [rcL, nL7, nL, List.map_cons, List.sum_cons, add_mul] at *
      omega

theorem ev7_zz (v : ℝ) : ev7 v V7.z = 0 := ev7_z v

theorem getD_rcL (v : ℝ) (R N0 W : ℕ) : ∀ (l : List V4) (A B i : ℕ), ev7 v ((rcL R N0 W A B l).getD i V7.z) =
    ev4 v (l.getD i V4.z) * ev4 v (rcw R (A + i * N0) (B + i * W))
  | [], A, B, i => by simp [rcL, ev7_z, ev4, V4.z]
  | w :: l, A, B, 0 => by simp [rcL, ev7_mul]
  | w :: l, A, B, i + 1 => by
      have := getD_rcL v R N0 W l (A + N0) (B + W) i
      simp only [rcL, List.getD_cons_succ]
      rw [this, show A + N0 + i * N0 = A + (i + 1) * N0 by ring, show B + W + i * W = B + (i + 1) * W by ring]

theorem coeff_eL7 (v : ℝ) : ∀ (l : List V7) (i : ℕ), (eL7 (X : ℝ[X]) (C v) l).coeff i = ev7 v (l.getD i V7.z)
  | [], i => by simp [eL7, ev7_z]
  | w :: l, i => by
      have e : ev7 (C v) w = C (ev7 v w) := by
        unfold ev7
        simp
      cases i with
      | zero => simp [eL7, e]
      | succ i => simp [eL7, e, coeff_C_succ, coeff_eL7 v l i]

/-- One word of a packed row. -/
theorem word1 {w : V4} (hw : w.n < hH) : 0 ≤ pk4 w + (off1 : ℕ) ∧ pk4 w + (off1 : ℕ) < (bB7 : ℤ) := by
  have h := (show Pk 1 w.n (pk4 w) from ⟨[w.mul ⟨1, 0, 0, 0⟩], by simp, by simp [nL7, V7.n, V4.mul, V4.n],
    by simp [eL7, ev7_mul, pk4_ev, ev4]⟩).pos hw
  simpa [off] using h

theorem peel {w : V4} (hw : w.n < hH) {q : ℤ} {T : ℕ} (h : (T : ℤ) = pk4 w + (off1 : ℕ) + (bB7 : ℤ) * q) :
    ((lo (sM 1) T : ℕ) : ℤ) = pk4 w + (off1 : ℕ) ∧ ((Nat.shiftRight T (sM 1) : ℕ) : ℤ) = q := by
  obtain ⟨a, b⟩ := word1 hw
  have b0 : (bB7 : ℤ) ≠ 0 := by
    intro h
    rw [h] at b
    omega
  have e : bB7 = 2 ^ sM 1 := by rw [← bB7_two, pow_one]
  constructor
  · rw [lo_eq, ← e, Int.natCast_mod, h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt a b]
  · rw [shr_eq, ← e, Int.natCast_div, h, Int.add_mul_ediv_left _ _ b0, Int.ediv_eq_zero_of_lt a b, zero_add]

theorem prS_eq (R N0 W : ℕ) : ∀ (k : ℕ) (l : List V4) (A B T : ℕ), l.length ≤ k → nL l < hH →
    (T : ℤ) = pkL l + (off k : ℕ) → (((prS R N0 W k A B T).1 : ℕ) : ℤ) - ((prS R N0 W k A B T).2 : ℕ) =
      eL7 (bB7 : ℤ) (bB : ℤ) (rcL R N0 W A B l)
  | 0, [], _, _, _, _, _, _ => by simp [prS, rcL, eL7]
  | 0, w :: l, _, _, _, h, _, _ => absurd h (by simp)
  | k + 1, l, A, B, T, h, hn, hT => by
      have st : ∀ (w : V4) (l' : List V4), w.n < hH → l'.length ≤ k → nL l' < hH →
          (T : ℤ) = pk4 w + (off1 : ℕ) + (bB7 : ℤ) * (pkL l' + (off k : ℕ)) →
          (((prS R N0 W (k + 1) A B T).1 : ℕ) : ℤ) - ((prS R N0 W (k + 1) A B T).2 : ℕ) =
            pk4 w * pk4 (rcw R A B) + (bB7 : ℤ) * eL7 (bB7 : ℤ) (bB : ℤ) (rcL R N0 W (A + N0) (B + W) l') := by
        intro w l' hw hl hn' e
        obtain ⟨p1, p2⟩ := peel hw e
        have ih := prS_eq R N0 W k l' (A + N0) (B + W) (Nat.shiftRight T (sM 1)) hl hn' p2
        have r := rcE_eq R A B
        show ((lo (sM 1) T * (rcE R A B).1 + off1 * (rcE R A B).2 +
            Nat.shiftLeft (prS R N0 W k (A + N0) (B + W) (Nat.shiftRight T (sM 1))).1 (sM 1) : ℕ) : ℤ) -
          ((lo (sM 1) T * (rcE R A B).2 + off1 * (rcE R A B).1 +
            Nat.shiftLeft (prS R N0 W k (A + N0) (B + W) (Nat.shiftRight T (sM 1))).2 (sM 1) : ℕ) : ℤ) = _
        rw [shl_eq, shl_eq, ← bB7_two, pow_one]
        push_cast
        rw [p1, ← ih, ← r]
        ring
      cases l with
      | nil =>
        have := st V4.z [] (by simp [V4.n, V4.z, hH]) (by simp) hn (by
          rw [hT]
          simp only [pkL, pk4, V4.z, off]
          push_cast
          ring)
        rw [this]
        simp [rcL, eL7, pk4, V4.z]
      | cons w l =>
        have hn' : w.n + nL l < hH := by simpa [nL] using hn
        rw [st w l (by omega) (by simpa using h) (by omega) (by
          rw [hT]
          simp only [pkL, off]
          push_cast
          ring)]
        simp only [rcL, eL7, ev7_mul, pk4_ev]

end FHTZeros.TM
