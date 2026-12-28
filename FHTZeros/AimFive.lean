import FHTZeros.FiveRange
import FHTZeros.DValue
import FHTZeros.DCell1
import FHTZeros.DCell2
import FHTZeros.DCell3

/-!
# The aim for the sixth powers

**`aim_five`**: C₅ and D₅ are never both zero. C₅ can vanish only near n = 0.4729 and n = 0.5247, and
D₅ has no zero there.
-/

namespace FHTZeros
open TM

/-- 6n and 7n are not whole near the two zeros. -/
theorem free_gap {n : ℝ} (hF : Free [2, 3, 4, 5] n)
    (h : (14142 < 30000 * n ∧ 30000 * n < 14235) ∨ (15694 < 30000 * n ∧ 30000 * n < 15787)) :
    Free [2, 3, 4, 5, 6, 7] n := by
  have no : ∀ (x : ℝ) (k z : ℤ), (k : ℝ) < x → x < k + 1 → x ≠ z := by
    intro x k z a b e
    rw [e] at a b
    have a' : k < z := by exact_mod_cast a
    have b' : z < k + 1 := by exact_mod_cast b
    omega
  intro q hq z
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hF 2 (by simp) z
  · exact hF 3 (by simp) z
  · exact hF 4 (by simp) z
  · exact hF 5 (by simp) z
  · rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact no _ 2 z (by push_cast; linarith) (by push_cast; linarith)
    · exact no _ 3 z (by push_cast; linarith) (by push_cast; linarith)
  · rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact no _ 3 z (by push_cast; linarith) (by push_cast; linarith)
    · exact no _ 3 z (by push_cast; linarith) (by push_cast; linarith)

/-- **C₅ and D₅ are never both zero.** -/
theorem aim_five : AimFive := by
  refine aim_five_iff.2 fun n h0 h1 hF z => ?_
  have h := cFive_zero h0 h1 hF z
  have hG := free_gap hF h
  refine ⟨hG, ?_⟩
  have cell : ∀ (c : CellA) (d : CellD) (N W : ℤ), c.p = ⟨N, W, 30000⟩ →
      (dFiveV (TM.five c eE) (dchain c.p (TM.five c eE) d) c.p d).ne = true → 0 < W →
      ((N - W : ℤ) : ℝ) ≤ 30000 * n → 30000 * n ≤ ((N + W : ℤ) : ℝ) → dFiveN n ≠ 0 :=
    fun c d N W e g hW lo hi => by
      refine dcell_ne c eE d (by rw [e]; norm_num) (by rw [e]; exact hW) g h0 h1 hG ?_ ?_
      · rw [e]
        push_cast at lo ⊢
        exact lo
      · rw [e]
        push_cast at hi ⊢
        exact hi
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact cell v1a v1d 14189 47 rfl v1_ok (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  · rcases le_total (30000 * n) 15741 with q | q
    · exact cell v2a v2d 15717 24 rfl v2_ok (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
    · exact cell v3a v3d 15764 24 rfl v3_ok (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

end FHTZeros
