import FHTZeros.SevenRange
import FHTZeros.SevenDValue
import FHTZeros.DSevenCell1
import FHTZeros.DSevenCell2
import FHTZeros.DSevenCell3
import FHTZeros.DSevenCell4
import FHTZeros.DSevenCell5
import FHTZeros.DSevenCell6

/-!
# The aim for the eighth powers

**`aim_seven`**: C₇ and D₇ are never both zero. C₇ can vanish only in six short intervals, and D₇ has no
zero there.
-/

namespace FHTZeros
open TM

/-- 8n and 9n are not whole near the six zeros. -/
theorem free_gap_seven {n : ℝ} (hF : Free [2, 3, 4, 5, 6, 7] n)
    (h : (4098 < 42000 * n ∧ 42000 * n < 4104) ∨
    (12364 < 42000 * n ∧ 42000 * n < 12371) ∨
    (22191 < 42000 * n ∧ 42000 * n < 22199) ∨
    (22922 < 42000 * n ∧ 42000 * n < 22930) ∨
    (29370 < 42000 * n ∧ 42000 * n < 29377) ∨
    (37003 < 42000 * n ∧ 42000 * n < 37010)) :
    Free [2, 3, 4, 5, 6, 7, 8, 9] n := by
  have no : ∀ (x : ℝ) (k z : ℤ), (k : ℝ) < x → x < k + 1 → x ≠ z := by
    intro x k z a b e
    rw [e] at a b
    have a' : k < z := by exact_mod_cast a
    have b' : z < k + 1 := by exact_mod_cast b
    omega
  intro q hq z
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hF 2 (by simp) z
  · exact hF 3 (by simp) z
  · exact hF 4 (by simp) z
  · exact hF 5 (by simp) z
  · exact hF 6 (by simp) z
  · exact hF 7 (by simp) z
  · rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact no _ 0 z (by push_cast; linarith) (by push_cast; linarith)
    · exact no _ 2 z (by push_cast; linarith) (by push_cast; linarith)
    · exact no _ 4 z (by push_cast; linarith) (by push_cast; linarith)
    · exact no _ 4 z (by push_cast; linarith) (by push_cast; linarith)
    · exact no _ 5 z (by push_cast; linarith) (by push_cast; linarith)
    · exact no _ 7 z (by push_cast; linarith) (by push_cast; linarith)
  · rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact no _ 0 z (by push_cast; linarith) (by push_cast; linarith)
    · exact no _ 2 z (by push_cast; linarith) (by push_cast; linarith)
    · exact no _ 4 z (by push_cast; linarith) (by push_cast; linarith)
    · exact no _ 4 z (by push_cast; linarith) (by push_cast; linarith)
    · exact no _ 6 z (by push_cast; linarith) (by push_cast; linarith)
    · exact no _ 7 z (by push_cast; linarith) (by push_cast; linarith)

/-- **C₇ and D₇ are never both zero.** -/
theorem aim_seven : AimSeven := by
  intro n h0 h1 hF
  by_cases z : Audible (7 * (n + 1)) (cSevenDensity n)
  · exact Or.inl z
  have h := cSeven_zero h0 h1 hF z
  have hG := free_gap_seven hF h
  refine Or.inr ⟨hG, ?_⟩
  have cell : ∀ (c : CellA) (d : CellD) (e : CellE) (N W : ℤ), c.p = ⟨N, W, 42000⟩ →
      (dSevenV (TM.five c eE) (dchain c.p (TM.five c eE) d) c.p e).ne = true → 0 < W →
      ((N - W : ℤ) : ℝ) ≤ 42000 * n → 42000 * n ≤ ((N + W : ℤ) : ℝ) → Audible (9 * (n + 1)) (dSevenDensity n) :=
    fun c d e N W i g hW lo hi => by
      refine dscell_ne c eE d e (by rw [i]; norm_num) (by rw [i]; exact hW) g h0 h1 hG ?_ ?_
      · rw [i]
        push_cast at lo ⊢
        exact lo
      · rw [i]
        push_cast at hi ⊢
        exact hi
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact cell w1a w1d w1e 4101 3 rfl w1_ok (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  · exact cell w2a w2d w2e 12367 4 rfl w2_ok (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  · exact cell w3a w3d w3e 22195 4 rfl w3_ok (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  · exact cell w4a w4d w4e 22926 4 rfl w4_ok (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  · exact cell w5a w5d w5e 29373 4 rfl w5_ok (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  · exact cell w6a w6d w6e 37006 4 rfl w6_ok (by norm_num) (by push_cast; linarith) (by push_cast; linarith)

end FHTZeros
