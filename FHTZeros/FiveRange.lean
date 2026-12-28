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
import FHTZeros.FiveCells16
import FHTZeros.FiveCells17
import FHTZeros.FiveCells18
import FHTZeros.FiveCells19
import FHTZeros.FiveCells20
import FHTZeros.FiveCells21
import FHTZeros.FiveCells22
import FHTZeros.FiveCells23
import FHTZeros.FiveCells24
import FHTZeros.FiveCells25
import FHTZeros.FiveCells26
import FHTZeros.FiveCells27
import FHTZeros.FiveCells28
import FHTZeros.FiveCells29
import FHTZeros.FiveCells30
import FHTZeros.FiveCells31
import FHTZeros.FiveCells32
import FHTZeros.FiveCells33
import FHTZeros.FiveCells34
import FHTZeros.FiveCells35
import FHTZeros.FiveCells36
import FHTZeros.FiveCells37
import FHTZeros.FiveCells38
import FHTZeros.FiveCells39
import FHTZeros.FiveCells40
import FHTZeros.FiveCells41
import FHTZeros.FiveCells42
import FHTZeros.FiveCells43
import FHTZeros.FiveCells44
import FHTZeros.FiveCells45
import FHTZeros.FiveCells46
import FHTZeros.FiveCells47
import FHTZeros.FiveCells48
import FHTZeros.FiveCells49
import FHTZeros.FiveCells50
import FHTZeros.FiveCells51
import FHTZeros.FiveCells52
import FHTZeros.FiveCells53
import FHTZeros.FiveCells54
import FHTZeros.FiveCells55
import FHTZeros.FiveCells56
import FHTZeros.FiveCells57
import FHTZeros.FiveCells58
import FHTZeros.FiveCells59

/-!
# C₅ ≠ 0 outside two short intervals

The two zeros of C₅ lie near n = 0.4729 and n = 0.5247.
-/

namespace FHTZeros
open TM

/-- **C₅ can vanish only near n = 0.4729 and n = 0.5247.** -/
theorem cFive_zero {n : ℝ} (h0 : 0 < n) (h1 : n < 1) (hF : Free [2, 3, 4, 5] n) (z : cFive n = 0) :
    (14175 < 30000 * n ∧ 30000 * n < 14191) ∨ (15727 < 30000 * n ∧ 30000 * n < 15759) := by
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
  have u01 := cell u01a u01c 0 300 rfl (by decide) u01_ok (by norm_num) (by push_cast; linarith)
  norm_num at u01
  have u02 := cell u02a u02c 406 106 rfl (by decide) u02_ok (by norm_num) (by push_cast; linarith)
  norm_num at u02
  have u03 := cell u03a u03c 618 108 rfl (by decide) u03_ok (by norm_num) (by push_cast; linarith)
  norm_num at u03
  have u04 := cell u04a u04c 937 214 rfl (by decide) u04_ok (by norm_num) (by push_cast; linarith)
  norm_num at u04
  have u05 := cell u05a u05c 1362 214 rfl (by decide) u05_ok (by norm_num) (by push_cast; linarith)
  norm_num at u05
  have u06 := cell u06a u06c 1787 214 rfl (by decide) u06_ok (by norm_num) (by push_cast; linarith)
  norm_num at u06
  have u07 := cell u07a u07c 2425 425 rfl (by decide) u07_ok (by norm_num) (by push_cast; linarith)
  norm_num at u07
  have u08 := cell u08a u08c 3275 425 rfl (by decide) u08_ok (by norm_num) (by push_cast; linarith)
  norm_num at u08
  have u09 := cell u09a u09c 4125 425 rfl (by decide) u09_ok (by norm_num) (by push_cast; linarith)
  norm_num at u09
  have u10 := cell u10a u10c 4975 425 rfl (by decide) u10_ok (by norm_num) (by push_cast; linarith)
  norm_num at u10
  have u11 := cell u11a u11c 6000 600 rfl (by decide) u11_ok (by norm_num) (by push_cast; linarith)
  norm_num at u11
  have u12 := cell u12a u12c 6682 84 rfl (by decide) u12_ok (by norm_num) (by push_cast; linarith)
  norm_num at u12
  have u13 := cell u13a u13c 6847 84 rfl (by decide) u13_ok (by norm_num) (by push_cast; linarith)
  norm_num at u13
  have u14 := cell u14a u14c 7012 84 rfl (by decide) u14_ok (by norm_num) (by push_cast; linarith)
  norm_num at u14
  have u15 := cell u15a u15c 7177 84 rfl (by decide) u15_ok (by norm_num) (by push_cast; linarith)
  norm_num at u15
  have u16 := cell u16a u16c 7500 240 rfl (by decide) u16_ok (by norm_num) (by push_cast; linarith)
  norm_num at u16
  have u17 := cell u17a u17c 8080 340 rfl (by decide) u17_ok (by norm_num) (by push_cast; linarith)
  norm_num at u17
  have u18 := cell u18a u18c 8760 340 rfl (by decide) u18_ok (by norm_num) (by push_cast; linarith)
  norm_num at u18
  have u19 := cell u19a u19c 10000 900 rfl (by decide) u19_ok (by norm_num) (by push_cast; linarith)
  norm_num at u19
  have u20 := cell u20a u20c 11150 250 rfl (by decide) u20_ok (by norm_num) (by push_cast; linarith)
  norm_num at u20
  have u21 := cell u21a u21c 12000 600 rfl (by decide) u21_ok (by norm_num) (by push_cast; linarith)
  norm_num at u21
  have u22 := cell u22a u22c 12862 264 rfl (by decide) u22_ok (by norm_num) (by push_cast; linarith)
  norm_num at u22
  have u23 := cell u23a u23c 13387 264 rfl (by decide) u23_ok (by norm_num) (by push_cast; linarith)
  norm_num at u23
  have u24 := cell u24a u24c 13781 131 rfl (by decide) u24_ok (by norm_num) (by push_cast; linarith)
  norm_num at u24
  have u25 := cell u25a u25c 13977 67 rfl (by decide) u25_ok (by norm_num) (by push_cast; linarith)
  norm_num at u25
  have u26 := cell u26a u26c 14109 66 rfl (by decide) u26_ok (by norm_num) (by push_cast; linarith)
  norm_num at u26
  rcases lt_or_ge (30000 * n) 14191 with g | g
  · exact Or.inl ⟨u26, g⟩
  have u27 := cell u27a u27c 14199 8 rfl (by decide) u27_ok (by norm_num) (by push_cast; linarith)
  norm_num at u27
  have u28 := cell u28a u28c 14223 18 rfl (by decide) u28_ok (by norm_num) (by push_cast; linarith)
  norm_num at u28
  have u29 := cell u29a u29c 14273 33 rfl (by decide) u29_ok (by norm_num) (by push_cast; linarith)
  norm_num at u29
  have u30 := cell u30a u30c 14371 67 rfl (by decide) u30_ok (by norm_num) (by push_cast; linarith)
  norm_num at u30
  have u31 := cell u31a u31c 14502 67 rfl (by decide) u31_ok (by norm_num) (by push_cast; linarith)
  norm_num at u31
  have u32 := cell u32a u32c 14634 66 rfl (by decide) u32_ok (by norm_num) (by push_cast; linarith)
  norm_num at u32
  have u33 := cell u33a u33c 15000 300 rfl (by decide) u33_ok (by norm_num) (by push_cast; linarith)
  norm_num at u33
  have u34 := cell u34a u34c 15365 67 rfl (by decide) u34_ok (by norm_num) (by push_cast; linarith)
  norm_num at u34
  have u35 := cell u35a u35c 15496 67 rfl (by decide) u35_ok (by norm_num) (by push_cast; linarith)
  norm_num at u35
  have u36 := cell u36a u36c 15627 67 rfl (by decide) u36_ok (by norm_num) (by push_cast; linarith)
  norm_num at u36
  have u37 := cell u37a u37c 15709 18 rfl (by decide) u37_ok (by norm_num) (by push_cast; linarith)
  norm_num at u37
  rcases lt_or_ge (30000 * n) 15759 with g' | g'
  · exact Or.inr ⟨u37, g'⟩
  have u38 := cell u38a u38c 15792 33 rfl (by decide) u38_ok (by norm_num) (by push_cast; linarith)
  norm_num at u38
  have u39 := cell u39a u39c 15956 131 rfl (by decide) u39_ok (by norm_num) (by push_cast; linarith)
  norm_num at u39
  have u40 := cell u40a u40c 16218 133 rfl (by decide) u40_ok (by norm_num) (by push_cast; linarith)
  norm_num at u40
  have u41 := cell u41a u41c 16612 264 rfl (by decide) u41_ok (by norm_num) (by push_cast; linarith)
  norm_num at u41
  have u42 := cell u42a u42c 17137 264 rfl (by decide) u42_ok (by norm_num) (by push_cast; linarith)
  norm_num at u42
  have u43 := cell u43a u43c 18000 600 rfl (by decide) u43_ok (by norm_num) (by push_cast; linarith)
  norm_num at u43
  have u44 := cell u44a u44c 19000 400 rfl (by decide) u44_ok (by norm_num) (by push_cast; linarith)
  norm_num at u44
  have u45 := cell u45a u45c 20000 600 rfl (by decide) u45_ok (by norm_num) (by push_cast; linarith)
  norm_num at u45
  have u46 := cell u46a u46c 20807 209 rfl (by decide) u46_ok (by norm_num) (by push_cast; linarith)
  norm_num at u46
  have u47 := cell u47a u47c 21222 209 rfl (by decide) u47_ok (by norm_num) (by push_cast; linarith)
  norm_num at u47
  have u48 := cell u48a u48c 21637 209 rfl (by decide) u48_ok (by norm_num) (by push_cast; linarith)
  norm_num at u48
  have u49 := cell u49a u49c 22052 209 rfl (by decide) u49_ok (by norm_num) (by push_cast; linarith)
  norm_num at u49
  have u50 := cell u50a u50c 22500 240 rfl (by decide) u50_ok (by norm_num) (by push_cast; linarith)
  norm_num at u50
  have u51 := cell u51a u51c 22920 180 rfl (by decide) u51_ok (by norm_num) (by push_cast; linarith)
  norm_num at u51
  have u52 := cell u52a u52c 24000 900 rfl (by decide) u52_ok (by norm_num) (by push_cast; linarith)
  norm_num at u52
  have u53 := cell u53a u53c 25462 564 rfl (by decide) u53_ok (by norm_num) (by push_cast; linarith)
  norm_num at u53
  have u54 := cell u54a u54c 26587 564 rfl (by decide) u54_ok (by norm_num) (by push_cast; linarith)
  norm_num at u54
  have u55 := cell u55a u55c 27712 564 rfl (by decide) u55_ok (by norm_num) (by push_cast; linarith)
  norm_num at u55
  have u56 := cell u56a u56c 28556 281 rfl (by decide) u56_ok (by norm_num) (by push_cast; linarith)
  norm_num at u56
  have u57 := cell u57a u57c 28977 142 rfl (by decide) u57_ok (by norm_num) (by push_cast; linarith)
  norm_num at u57
  have u58 := cell u58a u58c 29259 141 rfl (by decide) u58_ok (by norm_num) (by push_cast; linarith)
  norm_num at u58
  have u59 := cell u59a u59c 30000 600 rfl (by decide) u59_ok (by norm_num) (by push_cast; linarith)
  norm_num at u59
  linarith

end FHTZeros
