import FHTZeros.NearInt

/-!
# The numbers R/(A + Bν) for the finite part

`vR` finds a word close to `dD` R/(A + Bν) for integers A, B with |A| > |B|, or close to ν `dD` R/(A + Bν).
-/

namespace FHTZeros.TM
set_option linter.unusedVariables false

variable {n v : ℝ}

/-- The factor ν at a collision. -/
def pf (pole : Bool) (v : ℝ) : ℝ := if pole then v else 1

/-- The coefficients at odd places change their sign. -/
def V4.fl (w : V4) : V4 := ⟨w.a, -w.b, w.c, -w.d⟩
theorem ev4_fl (v : ℝ) (w : V4) : ev4 v w.fl = ev4 (-v) w := by
  unfold ev4 V4.fl
  push_cast
  ring
theorem n_fl (w : V4) : w.fl.n = w.n := by simp [V4.n, V4.fl]

/-- Three words of `rcw`. -/
def rc3 (R a b : ℕ) : V4 := ⟨(rcw R a b).a, (rcw R a b).b, (rcw R a b).c, 0⟩
/-- ν times three words -/
def V4.up (w : V4) : V4 := ⟨0, w.a, w.b, w.c⟩

/-- The word behind `vE`. -/
def vw (pole : Bool) (R a b : ℕ) : V4 := if pole then (rc3 R a b).up else rcw R a b
def vm (pole : Bool) (R a b : ℕ) : V4 := if pole then (rc3 R a b).fl.up else (rcw R a b).fl

section
attribute [local irreducible] dD lB bB
theorem vE_1 (pole : Bool) (R a b : ℕ) : (((vE pole R a b).1 : ℕ) : ℤ) - ((vE pole R a b).2.1 : ℕ) = pk4 (vw pole R a b) ∧
    (((vE pole R a b).1 : ℕ) : ℤ) + ((vE pole R a b).2.1 : ℕ) = pk4 (vm pole R a b) := by
  have k : ∀ a0 a1 a2 a3 : ℕ, (((Nat.add a0 (Nat.shiftLeft a2 (Nat.mul 2 lB)) : ℕ) : ℤ) -
      ((Nat.shiftLeft (Nat.add a1 (Nat.shiftLeft a3 (Nat.mul 2 lB))) lB : ℕ) : ℤ)) =
      pk4 ⟨a0, -(a1 : ℤ), a2, -(a3 : ℤ)⟩ ∧ (((Nat.add a0 (Nat.shiftLeft a2 (Nat.mul 2 lB)) : ℕ) : ℤ) +
      ((Nat.shiftLeft (Nat.add a1 (Nat.shiftLeft a3 (Nat.mul 2 lB))) lB : ℕ) : ℤ)) =
      pk4 ⟨a0, -(-(a1 : ℤ)), a2, -(-(a3 : ℤ))⟩ := by
    intro a0 a1 a2 a3
    show ((a0 + Nat.shiftLeft a2 (2 * lB) : ℕ) : ℤ) - ((Nat.shiftLeft (a1 + Nat.shiftLeft a3 (2 * lB)) lB : ℕ) : ℤ) = _ ∧
      ((a0 + Nat.shiftLeft a2 (2 * lB) : ℕ) : ℤ) + ((Nat.shiftLeft (a1 + Nat.shiftLeft a3 (2 * lB)) lB : ℕ) : ℤ) = _
    unfold pk4
    simp only [shl_eq, pow_mul', ← bB_two]
    push_cast
    constructor <;> ring
  have k3 : ∀ a0 a1 a2 : ℕ, (((Nat.shiftLeft (Nat.add a0 (Nat.shiftLeft a2 (Nat.mul 2 lB))) lB : ℕ) : ℤ) -
      ((Nat.shiftLeft a1 (Nat.mul 2 lB) : ℕ) : ℤ)) = pk4 ⟨0, a0, -(a1 : ℤ), a2⟩ ∧
      (((Nat.shiftLeft (Nat.add a0 (Nat.shiftLeft a2 (Nat.mul 2 lB))) lB : ℕ) : ℤ) +
      ((Nat.shiftLeft a1 (Nat.mul 2 lB) : ℕ) : ℤ)) = pk4 ⟨0, a0, -(-(a1 : ℤ)), a2⟩ := by
    intro a0 a1 a2
    show ((Nat.shiftLeft (a0 + Nat.shiftLeft a2 (2 * lB)) lB : ℕ) : ℤ) - ((Nat.shiftLeft a1 (2 * lB) : ℕ) : ℤ) = _ ∧
      ((Nat.shiftLeft (a0 + Nat.shiftLeft a2 (2 * lB)) lB : ℕ) : ℤ) + ((Nat.shiftLeft a1 (2 * lB) : ℕ) : ℤ) = _
    unfold pk4
    simp only [shl_eq, pow_mul', ← bB_two]
    push_cast
    constructor <;> ring
  cases pole
  · exact k (dD * R / a) (dD * R / a * b / a) (dD * R / a * b / a * b / a) (dD * R / a * b / a * b / a * b / a)
  · exact k3 (dD * R / a) (dD * R / a * b / a) (dD * R / a * b / a * b / a)
end

theorem three {v : ℝ} (hv : |v| ≤ 1) {a b c e p q : ℝ} (ha : |a| ≤ p) (hb : |b| ≤ p) (hc : |c| ≤ p)
    (he : |e| ≤ q) : |a + v * (b + v * (c + v * e))| ≤ 3 * p + q := by
  have m : ∀ (x y p q : ℝ), |x| ≤ p → |y| ≤ q → |x + v * y| ≤ p + q := by
    intro x y p q hx hy
    refine (abs_add_le _ _).trans (add_le_add hx ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans hy
  refine (m _ _ _ _ ha (m _ _ _ _ hb (m _ _ _ _ hc he))).trans (le_of_eq (by ring))

theorem rc3_err {v : ℝ} (hv : |v| ≤ 1) (R A B : ℕ) (h : B < A) : |(dD : ℝ) * R / (A + B * v) - ev4 v (rc3 R A B)| ≤
    (4 * A + B * ((dD * R / A * B / A * B / A : ℕ) : ℝ)) / (A - B) := by
  have hA : 0 < A := by omega
  have r : |(A + B * v) * ev4 v (rc3 R A B) - dD * R| ≤ 4 * A + B * ((dD * R / A * B / A * B / A : ℕ) : ℝ) := by
    unfold rc3 rcw ev4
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
    push_cast at e0 e1 e2 ⊢
    have A0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have f := three (v := v) hv (a := A * a0 - dD * R) (b := a0 * B - A * a1) (c := A * a2 - a1 * B) (e := B * a2)
      (p := A) (q := B * a2) (by rw [abs_le]; constructor <;> linarith [e0.1, e0.2])
      (by rw [abs_le]; constructor <;> linarith [e1.1, e1.2]) (by rw [abs_le]; constructor <;> linarith [e2.1, e2.2])
      (by rw [abs_of_nonneg (by positivity)])
    refine le_trans (le_of_eq ?_) (f.trans (by linarith))
    congr 1
    ring
  have d : (0 : ℝ) < A - B := by
    have : (B : ℝ) < A := by exact_mod_cast h
    linarith
  have k : (A : ℝ) - B ≤ A + B * v := by
    have := abs_le.1 hv
    nlinarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)]
  have p := d.trans_le k
  have e : (dD : ℝ) * R / (A + B * v) - ev4 v (rc3 R A B) = -((A + B * v) * ev4 v (rc3 R A B) - dD * R) / (A + B * v) := by
    field_simp
    ring
  rw [e, abs_div, abs_neg, abs_of_pos p]
  exact div_le_div₀ (by positivity) r d k

/-- The rounded error. -/
theorem fl_err {a b q : ℕ} (h : b < a) : (4 * (a : ℝ) + b * (q : ℝ)) / (a - b) ≤ ((12 + (q + 4) * b / (a - b) : ℕ) : ℝ) := by
  have D : 0 < a - b := by omega
  have Dr : (0 : ℝ) < ((a - b : ℕ) : ℝ) := by exact_mod_cast D
  have c : ((a - b : ℕ) : ℝ) = (a : ℝ) - b := Nat.cast_sub h.le
  rw [← c, div_le_iff₀ Dr]
  have t := Nat.lt_div_mul_add (a := (q + 4) * b) D
  have t2 : (((q + 4) * b : ℕ) : ℝ) ≤ (((q + 4) * b / (a - b) * (a - b) + (a - b) : ℕ) : ℝ) := by exact_mod_cast t.le
  push_cast [-Nat.cast_sub] at t2 ⊢
  nlinarith

theorem ev4_up (v : ℝ) (w : V4) : ev4 v (V4.up w) = v * (w.a + v * (w.b + v * w.c)) := by
  unfold ev4 V4.up
  push_cast
  ring

theorem rcw_n' (R a b : ℕ) (h : b < a) : (rcw R a b).n ≤ 4 * (dD * R / (a - b)) := by
  have s : ∀ x, x * b / a ≤ x := fun x => Nat.div_le_of_le_mul (by rw [mul_comm a]; exact Nat.mul_le_mul_left _ h.le)
  have a0 : dD * R / a ≤ dD * R / (a - b) := Nat.div_le_div_left (Nat.sub_le _ _) (by omega)
  unfold rcw V4.n
  simp only [Int.natAbs_neg, Int.natAbs_natCast]
  have a1 := s (dD * R / a)
  have a2 := s (dD * R / a * b / a)
  have a3 := s (dD * R / a * b / a * b / a)
  omega

theorem rc3_n (R a b : ℕ) : (rc3 R a b).up.n ≤ (rcw R a b).n ∧ (rc3 R a b).fl.up.n ≤ (rcw R a b).n := by
  unfold rc3 V4.up V4.fl V4.n
  simp only [Int.natAbs_neg, Int.natAbs_zero]
  constructor <;> omega

theorem vE_ok (hv : |v| ≤ 1) (pole : Bool) (R a b : ℕ) (h : 0 < (vE pole R a b).2.2.2) : (vE pole R a b).2.2.2 = a - b ∧ b < a ∧
    |pf pole v * (dD * R / (a + b * v)) - ev4 v (vw pole R a b)| ≤ ((vE pole R a b).2.2.1 : ℕ) ∧
    |pf pole v * (dD * R / (a - b * v)) - ev4 v (vm pole R a b)| ≤ ((vE pole R a b).2.2.1 : ℕ) ∧
    (vw pole R a b).n ≤ 4 * (dD * R / (a - b)) ∧ (vm pole R a b).n ≤ 4 * (dD * R / (a - b)) := by
  have hv' : |-v| ≤ 1 := by rwa [abs_neg]
  have n4 := rcw_n' R a b
  cases pole
  · have l : b < a := by
      have : 0 < a - b := h
      omega
    refine ⟨rfl, l, ?_, ?_, n4 l, ?_⟩
    · show |1 * _ - ev4 v (rcw R a b)| ≤ _
      rw [one_mul]
      exact (rcw_err hv R a b l).trans (fl_err l)
    · show |1 * _ - ev4 v (rcw R a b).fl| ≤ _
      rw [one_mul, ev4_fl]
      have := (rcw_err hv' R a b l).trans (fl_err l)
      rw [show (a : ℝ) + b * -v = a - b * v by ring] at this
      exact this
    · show (rcw R a b).fl.n ≤ _
      rw [n_fl]
      exact n4 l
  · have l : b < a := by
      have : 0 < a - b := h
      omega
    have k := rc3_n R a b
    refine ⟨rfl, l, ?_, ?_, k.1.trans (n4 l), k.2.trans (n4 l)⟩
    · show |v * _ - ev4 v (rc3 R a b).up| ≤ _
      have e : ev4 v (rc3 R a b).up = v * ev4 v (rc3 R a b) := by
        rw [ev4_up]
        simp [ev4, rc3]
      rw [e, ← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans ((rc3_err hv R a b l).trans (fl_err l))
    · show |v * _ - ev4 v (rc3 R a b).fl.up| ≤ _
      have e : ev4 v (rc3 R a b).fl.up = v * ev4 (-v) (rc3 R a b) := by
        rw [ev4_up]
        simp only [ev4, rc3, V4.fl]
        push_cast
        ring
      rw [e, ← mul_sub, abs_mul]
      have := (rc3_err hv' R a b l).trans (fl_err l)
      rw [show (a : ℝ) + b * -v = a - b * v by ring] at this
      exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans this

/-- **The word for** `dD`/δ, δ = (A + Bν)/R. -/
theorem vR_ok (hv : |v| ≤ 1) (pole : Bool) {R : ℕ} (hR : 0 < R) {A B : ℤ} {δ : ℝ} (hδ : (A : ℝ) + B * v = R * δ)
    (h0 : δ ≠ 0) (h : 0 < (vR pole R A B).2.2.2) :
    ∃ w : V4, (((vR pole R A B).1 : ℕ) : ℤ) - ((vR pole R A B).2.1 : ℕ) = pk4 w ∧
      |pf pole v * (dD / δ) - ev4 v w| ≤ ((vR pole R A B).2.2.1 : ℕ) ∧ w.n ≤ 4 * (dD * R / (vR pole R A B).2.2.2) ∧
      |pf pole v * (dD / δ)| ≤ ((dD * R / (vR pole R A B).2.2.2 + 1 : ℕ) : ℝ) := by
  have R0 : (0 : ℝ) < R := by exact_mod_cast hR
  have dl : (dD : ℝ) / δ = dD * R / (A + B * v) := by
    rw [hδ]
    field_simp
  have up : ∀ {D : ℕ} {x : ℝ}, 0 < D → |x| ≤ dD * R / D → |x| ≤ ((dD * R / D + 1 : ℕ) : ℝ) := by
    intro D x hD hx
    have Dr : (0 : ℝ) < D := by exact_mod_cast hD
    refine hx.trans ?_
    rw [div_le_iff₀ Dr]
    have t := Nat.lt_div_mul_add (a := dD * R) hD
    have t2 : ((dD * R : ℕ) : ℝ) ≤ ((dD * R / D * D + D : ℕ) : ℝ) := by exact_mod_cast t.le
    push_cast at t2 ⊢
    linarith
  by_cases c : (pole && Nat.beq A.natAbs 0) = true
  · -- the collision
    have c' : pole = true ∧ A.natAbs = 0 := by simpa using c
    have A0 : A = 0 := Int.natAbs_eq_zero.1 c'.2
    have D : (vR pole R A B).2.2.2 = B.natAbs := by
      unfold vR
      rw [c]
      cases B <;> rfl
    rw [D] at h ⊢
    have B0 : B ≠ 0 := by
      intro z
      rw [z] at h
      simp at h
    have Br : (B : ℝ) ≠ 0 := by exact_mod_cast B0
    have v0 : v ≠ 0 := by
      intro z
      rw [A0, z] at hδ
      simp at hδ
      rcases hδ with a | a
      · omega
      · exact h0 a
    have val : pf pole v * (dD / δ) = dD * R / B := by
      rw [dl, A0, c'.1]
      show v * _ = _
      push_cast
      rw [zero_add]
      field_simp
    have ab : ((B.natAbs : ℕ) : ℝ) = |(B : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    have q := dv_bd (dD * R) h
    have Bp : (0 : ℝ) < ((B.natAbs : ℕ) : ℝ) := by exact_mod_cast h
    have q1 : |(dD : ℝ) * R / ((B.natAbs : ℕ) : ℝ) - ((dD * R / B.natAbs : ℕ) : ℝ)| ≤ 1 := by
      rw [show (dD : ℝ) * R / ((B.natAbs : ℕ) : ℝ) - ((dD * R / B.natAbs : ℕ) : ℝ) =
        ((dD * R : ℕ) - (B.natAbs : ℕ) * ((dD * R / B.natAbs : ℕ) : ℝ)) / ((B.natAbs : ℕ) : ℝ) by
          push_cast
          field_simp, abs_div, abs_of_pos Bp, abs_of_nonneg q.1, div_le_one Bp]
      exact q.2
    have big : |pf pole v * (dD / δ)| ≤ ((dD * R / B.natAbs + 1 : ℕ) : ℝ) := by
      refine up h ?_
      rw [val, abs_div, abs_of_nonneg (by positivity), ab]
    rcases Int.natAbs_eq B with s | s
    · obtain ⟨b, hb⟩ : ∃ b, b = B.natAbs := ⟨_, rfl⟩
      rw [← hb] at s q1 ⊢
      refine ⟨⟨(dD * R / b : ℕ), 0, 0, 0⟩, ?_, ?_, by unfold V4.n; simp only [Int.natAbs_natCast, Int.natAbs_zero]; omega, by rwa [hb]⟩
      · unfold vR
        rw [c, s]
        show (((dD * R / b : ℕ) : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = _
        simp [pk4]
      · have t : (vR pole R A B).2.2.1 = 1 := by
          unfold vR
          rw [c]
          cases B <;> rfl
        rw [t, val, s]
        generalize dD * R / b = x at q1 ⊢
        simpa [ev4] using q1
    · obtain ⟨b, hb⟩ : ∃ b, b = B.natAbs := ⟨_, rfl⟩
      rw [← hb] at s q1 h ⊢
      refine ⟨⟨-((dD * R / b : ℕ) : ℤ), 0, 0, 0⟩, ?_, ?_, by unfold V4.n; simp only [Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_zero]; omega, by rwa [hb]⟩
      · unfold vR
        rw [c, s]
        cases b with
        | zero => exact absurd h (lt_irrefl _)
        | succ b =>
          show ((0 : ℕ) : ℤ) - (((dD * R / (b + 1) : ℕ) : ℕ) : ℤ) = _
          simp [pk4]
      · have t : (vR pole R A B).2.2.1 = 1 := by
          unfold vR
          rw [c]
          cases B <;> rfl
        rw [t, val, s]
        generalize dD * R / b = x at q1 ⊢
        rw [show (dD : ℝ) * R / ((-((b : ℕ) : ℤ) : ℤ) : ℝ) - ev4 v ⟨-((x : ℕ) : ℤ), 0, 0, 0⟩ =
          -((dD : ℝ) * R / ((b : ℕ) : ℝ) - ((x : ℕ) : ℝ)) by
            unfold ev4
            push_cast
            rw [div_neg]
            ring, abs_neg]
        simpa using q1
  · have c' : (pole && Nat.beq A.natAbs 0) = false := by simpa only [Bool.not_eq_true] using c
    obtain ⟨a, ha⟩ : ∃ a, a = A.natAbs := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = B.natAbs := ⟨_, rfl⟩
    have E : (vR pole R A B).2.2 = (vE pole R a b).2.2 := by
      unfold vR
      rw [c', ha, hb]
      cases A <;> cases B <;> rfl
    rw [E] at h ⊢
    obtain ⟨e1, lt, e2, e3, e4, e5⟩ := vE_ok hv pole R a b h
    obtain ⟨p1, p2⟩ := vE_1 pole R a b
    rw [e1] at h ⊢
    have Dr : ((a - b : ℕ) : ℝ) = (a : ℝ) - b := Nat.cast_sub lt.le
    have pt : |pf pole v| ≤ 1 := by cases pole <;> simp [pf, hv]
    have br : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    have ltr : (b : ℝ) < a := by exact_mod_cast lt
    have b1 := abs_le.1 hv
    have g : ∀ y : ℝ, (a : ℝ) - b ≤ |y| → |pf pole v * (dD * R / y)| ≤ ((dD * R / (a - b) + 1 : ℕ) : ℝ) := by
      intro y hy
      refine up h ?_
      rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ dD * R), Dr]
      exact (mul_le_of_le_one_left (by positivity) pt).trans (div_le_div_of_nonneg_left (by positivity) (by linarith) hy)
    have y1 : (a : ℝ) - b ≤ |(a : ℝ) + b * v| := le_trans (by nlinarith) (le_abs_self _)
    have y2 : (a : ℝ) - b ≤ |(a : ℝ) - b * v| := le_trans (by nlinarith) (le_abs_self _)
    have neg : ∀ w : V4, pk4 (w.sm (-1)) = -pk4 w ∧ ev4 v (w.sm (-1)) = -ev4 v w ∧ (w.sm (-1)).n = w.n := fun w =>
      ⟨by unfold pk4 V4.sm; ring, by rw [ev4_sm]; push_cast; ring, by rw [V4.n_sm]; simp⟩
    rw [dl]
    unfold vR
    rw [c', ← ha, ← hb]
    cases A with
    | ofNat x =>
      have ex : x = a := by rw [ha]; rfl
      cases B with
      | ofNat y =>
        have ey : y = b := by rw [hb]; rfl
        rw [ex, ey]
        exact ⟨_, p1, by exact_mod_cast e2, e4, by exact_mod_cast g _ y1⟩
      | negSucc y =>
        have ey : ((Int.negSucc y : ℤ) : ℝ) = -(b : ℝ) := by
          rw [hb, Int.cast_negSucc]
          rfl
        rw [ex, ey, show ((Int.ofNat a : ℤ) : ℝ) + -(b : ℝ) * v = a - b * v by simp; ring]
        exact ⟨_, by rw [← p2]; show ((((vE pole R a b).1 + (vE pole R a b).2.1 : ℕ) : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = _; push_cast; ring,
          e3, e5, g _ y2⟩
    | negSucc x =>
      have ex : ((Int.negSucc x : ℤ) : ℝ) = -(a : ℝ) := by
        rw [ha, Int.cast_negSucc]
        rfl
      cases B with
      | ofNat y =>
        have ey : y = b := by rw [hb]; rfl
        have f : ((Int.negSucc x : ℤ) : ℝ) + ((Int.ofNat y : ℤ) : ℝ) * v = -(a - b * v) := by
          rw [ex, ey]
          simp
          ring
        obtain ⟨n1, n2, n3⟩ := neg (vm pole R a b)
        rw [f, div_neg, mul_neg]
        refine ⟨(vm pole R a b).sm (-1), ?_, ?_, by rw [n3]; exact e5, by rw [abs_neg]; exact g _ y2⟩
        · rw [n1, ← p2]
          show ((0 : ℕ) : ℤ) - (((vE pole R a b).1 + (vE pole R a b).2.1 : ℕ) : ℤ) = _
          push_cast
          ring
        · rw [n2, ← neg_add', abs_neg, ← sub_eq_add_neg]
          exact e3
      | negSucc y =>
        have ey : ((Int.negSucc y : ℤ) : ℝ) = -(b : ℝ) := by
          rw [hb, Int.cast_negSucc]
          rfl
        have f : ((Int.negSucc x : ℤ) : ℝ) + ((Int.negSucc y : ℤ) : ℝ) * v = -(a + b * v) := by
          rw [ex, ey]
          ring
        obtain ⟨n1, n2, n3⟩ := neg (vw pole R a b)
        rw [f, div_neg, mul_neg]
        refine ⟨(vw pole R a b).sm (-1), ?_, ?_, by rw [n3]; exact e4, by rw [abs_neg]; exact g _ y1⟩
        · rw [n1, ← p1]
          show ((((vE pole R a b).2.1 : ℕ) : ℕ) : ℤ) - (((vE pole R a b).1 : ℕ) : ℤ) = _
          ring
        · rw [n2, ← neg_add', abs_neg, ← sub_eq_add_neg]
          exact e2

end FHTZeros.TM
