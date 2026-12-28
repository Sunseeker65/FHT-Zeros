import FHTZeros.FiveValue
import FHTZeros.FiveCells01
import FHTZeros.FiveCells02
import FHTZeros.FiveCells03
import FHTZeros.FiveCells04
import FHTZeros.FiveCells05
import FHTZeros.FiveCells06
import FHTZeros.FiveCells07
import FHTZeros.FiveCells08
import FHTZeros.FiveCells09
import FHTZeros.FiveCells10
import FHTZeros.FiveCells11
import FHTZeros.FiveCells12
import FHTZeros.FiveCells13
import FHTZeros.FiveCells14
import FHTZeros.FiveCells15

/-!
# C₅ ≠ 0 outside two short intervals

The two zeros of C₅ lie near n = 0.4729 and n = 0.5247.
-/

namespace FHTZeros
open TM

/-- **C₅ can vanish only near n = 0.4729 and n = 0.5247.** -/
theorem cFive_zero {n : ℝ} (h0 : 0 < n) (h1 : n < 1) (hF : Free [2, 3, 4, 5] n) (z : cFive n = 0) :
    (14142 < 30000 * n ∧ 30000 * n < 14235) ∨ (15694 < 30000 * n ∧ 30000 * n < 15787) := by
  have cell : ∀ (c : CellA) (d : CellC) (N W : ℤ), c.p = ⟨N, W, 30000⟩ → (d.pole = false ∨ d.q = 0) →
      (cFiveV (TM.five c eE) c.p d).ne = true → 0 < W → ((N - W : ℤ) : ℝ) ≤ 30000 * n →
      ((N + W : ℤ) : ℝ) < 30000 * n := fun c d N W e hq g hW lo => by
    by_contra q
    refine cell_ne c eE d (by rw [e]; norm_num) (by rw [e]; exact hW) hq g h0 h1 hF ?_ ?_ z
    · rw [e]
      push_cast at lo ⊢
      exact lo
    · rw [e]
      push_cast at q ⊢
      exact not_lt.1 q
  have u01 := cell u01a u01c 0 1200 rfl (by decide) u01_ok (by norm_num) (by push_cast; linarith)
  norm_num at u01
  have u02 := cell u02a u02c 1850 650 rfl (by decide) u02_ok (by norm_num) (by push_cast; linarith)
  norm_num at u02
  have u03 := cell u03a u03c 3150 650 rfl (by decide) u03_ok (by norm_num) (by push_cast; linarith)
  norm_num at u03
  have u04 := cell u04a u04c 4450 650 rfl (by decide) u04_ok (by norm_num) (by push_cast; linarith)
  norm_num at u04
  have u05 := cell u05a u05c 6000 900 rfl (by decide) u05_ok (by norm_num) (by push_cast; linarith)
  norm_num at u05
  have u06 := cell u06a u06c 6945 45 rfl (by decide) u06_ok (by norm_num) (by push_cast; linarith)
  norm_num at u06
  have u07 := cell u07a u07c 7035 45 rfl (by decide) u07_ok (by norm_num) (by push_cast; linarith)
  norm_num at u07
  have u08 := cell u08a u08c 7125 45 rfl (by decide) u08_ok (by norm_num) (by push_cast; linarith)
  norm_num at u08
  have u09 := cell u09a u09c 7215 45 rfl (by decide) u09_ok (by norm_num) (by push_cast; linarith)
  norm_num at u09
  have u10 := cell u10a u10c 7500 240 rfl (by decide) u10_ok (by norm_num) (by push_cast; linarith)
  norm_num at u10
  have u11 := cell u11a u11c 8005 265 rfl (by decide) u11_ok (by norm_num) (by push_cast; linarith)
  norm_num at u11
  have u12 := cell u12a u12c 8535 265 rfl (by decide) u12_ok (by norm_num) (by push_cast; linarith)
  norm_num at u12
  have u13 := cell u13a u13c 10000 1200 rfl (by decide) u13_ok (by norm_num) (by push_cast; linarith)
  norm_num at u13
  have u14 := cell u14a u14c 12000 900 rfl (by decide) u14_ok (by norm_num) (by push_cast; linarith)
  norm_num at u14
  have u15 := cell u15a u15c 13275 375 rfl (by decide) u15_ok (by norm_num) (by push_cast; linarith)
  norm_num at u15
  have u16 := cell u16a u16c 13837 189 rfl (by decide) u16_ok (by norm_num) (by push_cast; linarith)
  norm_num at u16
  have u17 := cell u17a u17c 14071 48 rfl (by decide) u17_ok (by norm_num) (by push_cast; linarith)
  norm_num at u17
  have u18 := cell u18a u18c 14129 13 rfl (by decide) u18_ok (by norm_num) (by push_cast; linarith)
  norm_num at u18
  rcases lt_or_ge (30000 * n) 14235 with g | g
  · exact Or.inl ⟨u18, g⟩
  have u19 := cell u19a u19c 14247 12 rfl (by decide) u19_ok (by norm_num) (by push_cast; linarith)
  norm_num at u19
  have u20 := cell u20a u20c 14282 25 rfl (by decide) u20_ok (by norm_num) (by push_cast; linarith)
  norm_num at u20
  have u21 := cell u21a u21c 14353 47 rfl (by decide) u21_ok (by norm_num) (by push_cast; linarith)
  norm_num at u21
  have u22 := cell u22a u22c 15000 600 rfl (by decide) u22_ok (by norm_num) (by push_cast; linarith)
  norm_num at u22
  have u23 := cell u23a u23c 15646 48 rfl (by decide) u23_ok (by norm_num) (by push_cast; linarith)
  norm_num at u23
  rcases lt_or_ge (30000 * n) 15787 with g' | g'
  · exact Or.inr ⟨u23, g'⟩
  have u24 := cell u24a u24c 15881 94 rfl (by decide) u24_ok (by norm_num) (by push_cast; linarith)
  norm_num at u24
  have u25 := cell u25a u25c 16162 189 rfl (by decide) u25_ok (by norm_num) (by push_cast; linarith)
  norm_num at u25
  have u26 := cell u26a u26c 16725 375 rfl (by decide) u26_ok (by norm_num) (by push_cast; linarith)
  norm_num at u26
  have u27 := cell u27a u27c 18000 900 rfl (by decide) u27_ok (by norm_num) (by push_cast; linarith)
  norm_num at u27
  have u28 := cell u28a u28c 19000 100 rfl (by decide) u28_ok (by norm_num) (by push_cast; linarith)
  norm_num at u28
  have u29 := cell u29a u29c 20000 900 rfl (by decide) u29_ok (by norm_num) (by push_cast; linarith)
  norm_num at u29
  have u30 := cell u30a u30c 21070 170 rfl (by decide) u30_ok (by norm_num) (by push_cast; linarith)
  norm_num at u30
  have u31 := cell u31a u31c 21410 170 rfl (by decide) u31_ok (by norm_num) (by push_cast; linarith)
  norm_num at u31
  have u32 := cell u32a u32c 21750 170 rfl (by decide) u32_ok (by norm_num) (by push_cast; linarith)
  norm_num at u32
  have u33 := cell u33a u33c 22090 170 rfl (by decide) u33_ok (by norm_num) (by push_cast; linarith)
  norm_num at u33
  have u34 := cell u34a u34c 22500 240 rfl (by decide) u34_ok (by norm_num) (by push_cast; linarith)
  norm_num at u34
  have u35 := cell u35a u35c 23070 330 rfl (by decide) u35_ok (by norm_num) (by push_cast; linarith)
  norm_num at u35
  have u36 := cell u36a u36c 24000 600 rfl (by decide) u36_ok (by norm_num) (by push_cast; linarith)
  norm_num at u36
  have u37 := cell u37a u37c 25237 639 rfl (by decide) u37_ok (by norm_num) (by push_cast; linarith)
  norm_num at u37
  have u38 := cell u38a u38c 26193 320 rfl (by decide) u38_ok (by norm_num) (by push_cast; linarith)
  norm_num at u38
  have u39 := cell u39a u39c 26831 319 rfl (by decide) u39_ok (by norm_num) (by push_cast; linarith)
  norm_num at u39
  have u40 := cell u40a u40c 27468 320 rfl (by decide) u40_ok (by norm_num) (by push_cast; linarith)
  norm_num at u40
  have u41 := cell u41a u41c 28106 319 rfl (by decide) u41_ok (by norm_num) (by push_cast; linarith)
  norm_num at u41
  have u42 := cell u42a u42c 28743 320 rfl (by decide) u42_ok (by norm_num) (by push_cast; linarith)
  norm_num at u42
  have u43 := cell u43a u43c 29221 161 rfl (by decide) u43_ok (by norm_num) (by push_cast; linarith)
  norm_num at u43
  have u44 := cell u44a u44c 29540 161 rfl (by decide) u44_ok (by norm_num) (by push_cast; linarith)
  norm_num at u44
  have u45 := cell u45a u45c 30000 300 rfl (by decide) u45_ok (by norm_num) (by push_cast; linarith)
  norm_num at u45
  linarith

end FHTZeros
