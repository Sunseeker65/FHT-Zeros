import FHTZeros.SevenValue
import FHTZeros.SevenCell001
import FHTZeros.SevenCell002
import FHTZeros.SevenCell003
import FHTZeros.SevenCell004
import FHTZeros.SevenCell005
import FHTZeros.SevenCell006
import FHTZeros.SevenCell007
import FHTZeros.SevenCell008
import FHTZeros.SevenCell009
import FHTZeros.SevenCell010
import FHTZeros.SevenCell011
import FHTZeros.SevenCell012
import FHTZeros.SevenCell013
import FHTZeros.SevenCell014
import FHTZeros.SevenCell015
import FHTZeros.SevenCell016
import FHTZeros.SevenCell017
import FHTZeros.SevenCell018
import FHTZeros.SevenCell019
import FHTZeros.SevenCell020
import FHTZeros.SevenCell021
import FHTZeros.SevenCell022
import FHTZeros.SevenCell023
import FHTZeros.SevenCell024
import FHTZeros.SevenCell025
import FHTZeros.SevenCell026
import FHTZeros.SevenCell027
import FHTZeros.SevenCell028
import FHTZeros.SevenCell029
import FHTZeros.SevenCell030
import FHTZeros.SevenCell031
import FHTZeros.SevenCell032
import FHTZeros.SevenCell033
import FHTZeros.SevenCell034
import FHTZeros.SevenCell035
import FHTZeros.SevenCell036
import FHTZeros.SevenCell037
import FHTZeros.SevenCell038
import FHTZeros.SevenCell039
import FHTZeros.SevenCell040
import FHTZeros.SevenCell041
import FHTZeros.SevenCell042
import FHTZeros.SevenCell043
import FHTZeros.SevenCell044
import FHTZeros.SevenCell045
import FHTZeros.SevenCell046
import FHTZeros.SevenCell047
import FHTZeros.SevenCell048
import FHTZeros.SevenCell049
import FHTZeros.SevenCell050
import FHTZeros.SevenCell051
import FHTZeros.SevenCell052
import FHTZeros.SevenCell053
import FHTZeros.SevenCell054
import FHTZeros.SevenCell055
import FHTZeros.SevenCell056
import FHTZeros.SevenCell057
import FHTZeros.SevenCell058
import FHTZeros.SevenCell059
import FHTZeros.SevenCell060
import FHTZeros.SevenCell061
import FHTZeros.SevenCell062
import FHTZeros.SevenCell063
import FHTZeros.SevenCell064
import FHTZeros.SevenCell065
import FHTZeros.SevenCell066
import FHTZeros.SevenCell067
import FHTZeros.SevenCell068
import FHTZeros.SevenCell069
import FHTZeros.SevenCell070
import FHTZeros.SevenCell071
import FHTZeros.SevenCell072
import FHTZeros.SevenCell073
import FHTZeros.SevenCell074
import FHTZeros.SevenCell075
import FHTZeros.SevenCell076
import FHTZeros.SevenCell077
import FHTZeros.SevenCell078
import FHTZeros.SevenCell079
import FHTZeros.SevenCell080
import FHTZeros.SevenCell081
import FHTZeros.SevenCell082
import FHTZeros.SevenCell083
import FHTZeros.SevenCell084
import FHTZeros.SevenCell085
import FHTZeros.SevenCell086
import FHTZeros.SevenCell087
import FHTZeros.SevenCell088
import FHTZeros.SevenCell089
import FHTZeros.SevenCell090
import FHTZeros.SevenCell091
import FHTZeros.SevenCell092
import FHTZeros.SevenCell093
import FHTZeros.SevenCell094
import FHTZeros.SevenCell095
import FHTZeros.SevenCell096
import FHTZeros.SevenCell097
import FHTZeros.SevenCell098
import FHTZeros.SevenCell099
import FHTZeros.SevenCell100
import FHTZeros.SevenCell101
import FHTZeros.SevenCell102
import FHTZeros.SevenCell103
import FHTZeros.SevenCell104
import FHTZeros.SevenCell105
import FHTZeros.SevenCell106
import FHTZeros.SevenCell107
import FHTZeros.SevenCell108
import FHTZeros.SevenCell109
import FHTZeros.SevenCell110
import FHTZeros.SevenCell111
import FHTZeros.SevenCell112
import FHTZeros.SevenCell113
import FHTZeros.SevenCell114
import FHTZeros.SevenCell115
import FHTZeros.SevenCell116
import FHTZeros.SevenCell117
import FHTZeros.SevenCell118
import FHTZeros.SevenCell119
import FHTZeros.SevenCell120
import FHTZeros.SevenCell121
import FHTZeros.SevenCell122
import FHTZeros.SevenCell123
import FHTZeros.SevenCell124
import FHTZeros.SevenCell125
import FHTZeros.SevenCell126
import FHTZeros.SevenCell127
import FHTZeros.SevenCell128
import FHTZeros.SevenCell129
import FHTZeros.SevenCell130
import FHTZeros.SevenCell131
import FHTZeros.SevenCell132
import FHTZeros.SevenCell133
import FHTZeros.SevenCell134
import FHTZeros.SevenCell135
import FHTZeros.SevenCell136
import FHTZeros.SevenCell137
import FHTZeros.SevenCell138
import FHTZeros.SevenCell139
import FHTZeros.SevenCell140
import FHTZeros.SevenCell141
import FHTZeros.SevenCell142
import FHTZeros.SevenCell143
import FHTZeros.SevenCell144
import FHTZeros.SevenCell145
import FHTZeros.SevenCell146
import FHTZeros.SevenCell147
import FHTZeros.SevenCell148
import FHTZeros.SevenCell149
import FHTZeros.SevenCell150
import FHTZeros.SevenCell151
import FHTZeros.SevenCell152
import FHTZeros.SevenCell153
import FHTZeros.SevenCell154
import FHTZeros.SevenCell155
import FHTZeros.SevenCell156
import FHTZeros.SevenCell157
import FHTZeros.SevenCell158
import FHTZeros.SevenCell159
import FHTZeros.SevenCell160
import FHTZeros.SevenCell161
import FHTZeros.SevenCell162
import FHTZeros.SevenCell163
import FHTZeros.SevenCell164
import FHTZeros.SevenCell165
import FHTZeros.SevenCell166
import FHTZeros.SevenCell167
import FHTZeros.SevenCell168
import FHTZeros.SevenCell169
import FHTZeros.SevenCell170
import FHTZeros.SevenCell171
import FHTZeros.SevenCell172

/-!
# C₇ ≠ 0 outside six short intervals

The six zeros of C₇ lie near n = 0.0976, 0.2945, 0.5284, 0.5459, 0.6994 and 0.8811.
-/

namespace FHTZeros
open TM

/-- One cell: a zero of C₇ that is not left of it is right of it. -/
theorem seven_step {n : ℝ} (h0 : 0 < n) (h1 : n < 1) (hF : Free [2, 3, 4, 5, 6, 7] n)
    (z : ¬Audible (7 * (n + 1)) (cSevenDensity n)) (c : CellA) (d : CellS) (N W : ℤ) (e : c.p = ⟨N, W, 42000⟩)
    (hq : d.pole = false ∨ d.q1 = 0 ∧ d.q3 = 0) (g : (cSevenV (TM.five c eE) c.p d).ne = true) (hW : 0 < W)
    (lo : ((N - W : ℤ) : ℝ) ≤ 42000 * n) : ((N + W : ℤ) : ℝ) < 42000 * n := by
  by_contra q
  refine z (scell_ne c eE d (by rw [e]; norm_num) (by rw [e]; exact hW) hq g h0 h1 hF ?_ ?_)
  · rw [e]
    push_cast at lo ⊢
    exact lo
  · rw [e]
    push_cast at q ⊢
    exact not_lt.1 q

section
variable {n : ℝ} (h0 : 0 < n) (h1 : n < 1) (hF : Free [2, 3, 4, 5, 6, 7] n)
  (z : ¬Audible (7 * (n + 1)) (cSevenDensity n))
include h0 h1 hF z

theorem seven_part1 (lo : (0 : ℝ) ≤ 42000 * n) : (4098 : ℝ) < 42000 * n := by
  have s001 := seven_step h0 h1 hF z s001a s001c 0 200 rfl (by decide) s001_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s001
  have s002 := seven_step h0 h1 hF z s002a s002c 262 64 rfl (by decide) s002_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s002
  have s003 := seven_step h0 h1 hF z s003a s003c 387 64 rfl (by decide) s003_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s003
  have s004 := seven_step h0 h1 hF z s004a s004c 575 125 rfl (by decide) s004_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s004
  have s005 := seven_step h0 h1 hF z s005a s005c 825 125 rfl (by decide) s005_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s005
  have s006 := seven_step h0 h1 hF z s006a s006c 1075 125 rfl (by decide) s006_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s006
  have s007 := seven_step h0 h1 hF z s007a s007c 1325 125 rfl (by decide) s007_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s007
  have s008 := seven_step h0 h1 hF z s008a s008c 1575 125 rfl (by decide) s008_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s008
  have s009 := seven_step h0 h1 hF z s009a s009c 1825 125 rfl (by decide) s009_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s009
  have s010 := seven_step h0 h1 hF z s010a s010c 2075 125 rfl (by decide) s010_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s010
  have s011 := seven_step h0 h1 hF z s011a s011c 2325 125 rfl (by decide) s011_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s011
  have s012 := seven_step h0 h1 hF z s012a s012c 2575 125 rfl (by decide) s012_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s012
  have s013 := seven_step h0 h1 hF z s013a s013c 2825 125 rfl (by decide) s013_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s013
  have s014 := seven_step h0 h1 hF z s014a s014c 3075 125 rfl (by decide) s014_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s014
  have s015 := seven_step h0 h1 hF z s015a s015c 3325 125 rfl (by decide) s015_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s015
  have s016 := seven_step h0 h1 hF z s016a s016c 3575 125 rfl (by decide) s016_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s016
  have s017 := seven_step h0 h1 hF z s017a s017c 3762 64 rfl (by decide) s017_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s017
  have s018 := seven_step h0 h1 hF z s018a s018c 3887 64 rfl (by decide) s018_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s018
  have s019 := seven_step h0 h1 hF z s019a s019c 4012 64 rfl (by decide) s019_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s019
  have s020 := seven_step h0 h1 hF z s020a s020c 4082 9 rfl (by decide) s020_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s020
  have s021 := seven_step h0 h1 hF z s021a s021c 4094 4 rfl (by decide) s021_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s021
  exact s021

theorem seven_part2 (lo : (4104 : ℝ) ≤ 42000 * n) : (12364 : ℝ) < 42000 * n := by
  have s022 := seven_step h0 h1 hF z s022a s022c 4121 17 rfl (by decide) s022_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s022
  have s023 := seven_step h0 h1 hF z s023a s023c 4168 33 rfl (by decide) s023_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s023
  have s024 := seven_step h0 h1 hF z s024a s024c 4262 64 rfl (by decide) s024_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s024
  have s025 := seven_step h0 h1 hF z s025a s025c 4387 64 rfl (by decide) s025_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s025
  have s026 := seven_step h0 h1 hF z s026a s026c 4575 125 rfl (by decide) s026_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s026
  have s027 := seven_step h0 h1 hF z s027a s027c 4825 125 rfl (by decide) s027_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s027
  have s028 := seven_step h0 h1 hF z s028a s028c 5075 125 rfl (by decide) s028_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s028
  have s029 := seven_step h0 h1 hF z s029a s029c 5325 125 rfl (by decide) s029_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s029
  have s030 := seven_step h0 h1 hF z s030a s030c 5575 125 rfl (by decide) s030_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s030
  have s031 := seven_step h0 h1 hF z s031a s031c 6000 300 rfl (by decide) s031_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s031
  have s032 := seven_step h0 h1 hF z s032a s032c 6525 225 rfl (by decide) s032_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s032
  have s033 := seven_step h0 h1 hF z s033a s033c 7000 250 rfl (by decide) s033_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s033
  have s034 := seven_step h0 h1 hF z s034a s034c 7462 214 rfl (by decide) s034_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s034
  have s035 := seven_step h0 h1 hF z s035a s035c 7887 214 rfl (by decide) s035_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s035
  have s036 := seven_step h0 h1 hF z s036a s036c 8400 300 rfl (by decide) s036_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s036
  have s037 := seven_step h0 h1 hF z s037a s037c 8958 258 rfl (by decide) s037_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s037
  have s038 := seven_step h0 h1 hF z s038a s038c 9474 260 rfl (by decide) s038_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s038
  have s039 := seven_step h0 h1 hF z s039a s039c 9862 129 rfl (by decide) s039_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s039
  have s040 := seven_step h0 h1 hF z s040a s040c 10120 131 rfl (by decide) s040_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s040
  have s041 := seven_step h0 h1 hF z s041a s041c 10500 250 rfl (by decide) s041_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s041
  have s042 := seven_step h0 h1 hF z s042a s042c 10881 131 rfl (by decide) s042_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s042
  have s043 := seven_step h0 h1 hF z s043a s043c 11143 133 rfl (by decide) s043_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s043
  have s044 := seven_step h0 h1 hF z s044a s044c 11406 131 rfl (by decide) s044_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s044
  have s045 := seven_step h0 h1 hF z s045a s045c 11668 133 rfl (by decide) s045_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s045
  have s046 := seven_step h0 h1 hF z s046a s046c 12000 200 rfl (by decide) s046_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s046
  have s047 := seven_step h0 h1 hF z s047a s047c 12262 64 rfl (by decide) s047_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s047
  have s048 := seven_step h0 h1 hF z s048a s048c 12340 17 rfl (by decide) s048_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s048
  have s049 := seven_step h0 h1 hF z s049a s049c 12359 5 rfl (by decide) s049_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s049
  exact s049

theorem seven_part3 (lo : (12371 : ℝ) ≤ 42000 * n) : (22191 : ℝ) < 42000 * n := by
  have s050 := seven_step h0 h1 hF z s050a s050c 12379 8 rfl (by decide) s050_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s050
  have s051 := seven_step h0 h1 hF z s051a s051c 12418 33 rfl (by decide) s051_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s051
  have s052 := seven_step h0 h1 hF z s052a s052c 12575 125 rfl (by decide) s052_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s052
  have s053 := seven_step h0 h1 hF z s053a s053c 12950 250 rfl (by decide) s053_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s053
  have s054 := seven_step h0 h1 hF z s054a s054c 13325 125 rfl (by decide) s054_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s054
  have s055 := seven_step h0 h1 hF z s055a s055c 13575 125 rfl (by decide) s055_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s055
  have s056 := seven_step h0 h1 hF z s056a s056c 14000 300 rfl (by decide) s056_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s056
  have s057 := seven_step h0 h1 hF z s057a s057c 14437 139 rfl (by decide) s057_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s057
  have s058 := seven_step h0 h1 hF z s058a s058c 14712 139 rfl (by decide) s058_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s058
  have s059 := seven_step h0 h1 hF z s059a s059c 15125 275 rfl (by decide) s059_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s059
  have s060 := seven_step h0 h1 hF z s060a s060c 15675 275 rfl (by decide) s060_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s060
  have s061 := seven_step h0 h1 hF z s061a s061c 16225 275 rfl (by decide) s061_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s061
  have s062 := seven_step h0 h1 hF z s062a s062c 16800 300 rfl (by decide) s062_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s062
  have s063 := seven_step h0 h1 hF z s063a s063c 17275 175 rfl (by decide) s063_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s063
  have s064 := seven_step h0 h1 hF z s064a s064c 17625 175 rfl (by decide) s064_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s064
  have s065 := seven_step h0 h1 hF z s065a s065c 18000 200 rfl (by decide) s065_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s065
  have s066 := seven_step h0 h1 hF z s066a s066c 18330 130 rfl (by decide) s066_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s066
  have s067 := seven_step h0 h1 hF z s067a s067c 18590 130 rfl (by decide) s067_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s067
  have s068 := seven_step h0 h1 hF z s068a s068c 18850 130 rfl (by decide) s068_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s068
  have s069 := seven_step h0 h1 hF z s069a s069c 19110 130 rfl (by decide) s069_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s069
  have s070 := seven_step h0 h1 hF z s070a s070c 19370 130 rfl (by decide) s070_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s070
  have s071 := seven_step h0 h1 hF z s071a s071c 19630 130 rfl (by decide) s071_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s071
  have s072 := seven_step h0 h1 hF z s072a s072c 19890 130 rfl (by decide) s072_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s072
  have s073 := seven_step h0 h1 hF z s073a s073c 20150 130 rfl (by decide) s073_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s073
  have s074 := seven_step h0 h1 hF z s074a s074c 20410 130 rfl (by decide) s074_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s074
  have s075 := seven_step h0 h1 hF z s075a s075c 20605 65 rfl (by decide) s075_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s075
  have s076 := seven_step h0 h1 hF z s076a s076c 20702 34 rfl (by decide) s076_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s076
  have s077 := seven_step h0 h1 hF z s077a s077c 20767 34 rfl (by decide) s077_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s077
  have s078 := seven_step h0 h1 hF z s078a s078c 21000 200 rfl (by decide) s078_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s078
  have s079 := seven_step h0 h1 hF z s079a s079c 21232 34 rfl (by decide) s079_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s079
  have s080 := seven_step h0 h1 hF z s080a s080c 21297 34 rfl (by decide) s080_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s080
  have s081 := seven_step h0 h1 hF z s081a s081c 21395 65 rfl (by decide) s081_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s081
  have s082 := seven_step h0 h1 hF z s082a s082c 21525 65 rfl (by decide) s082_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s082
  have s083 := seven_step h0 h1 hF z s083a s083c 21655 65 rfl (by decide) s083_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s083
  have s084 := seven_step h0 h1 hF z s084a s084c 21785 65 rfl (by decide) s084_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s084
  have s085 := seven_step h0 h1 hF z s085a s085c 21915 65 rfl (by decide) s085_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s085
  have s086 := seven_step h0 h1 hF z s086a s086c 22045 65 rfl (by decide) s086_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s086
  have s087 := seven_step h0 h1 hF z s087a s087c 22142 34 rfl (by decide) s087_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s087
  have s088 := seven_step h0 h1 hF z s088a s088c 22183 8 rfl (by decide) s088_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s088
  exact s088

theorem seven_part4 (lo : (22199 : ℝ) ≤ 42000 * n) : (22922 : ℝ) < 42000 * n := by
  have s089 := seven_step h0 h1 hF z s089a s089c 22203 4 rfl (by decide) s089_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s089
  have s090 := seven_step h0 h1 hF z s090a s090c 22223 18 rfl (by decide) s090_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s090
  have s091 := seven_step h0 h1 hF z s091a s091c 22305 65 rfl (by decide) s091_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s091
  have s092 := seven_step h0 h1 hF z s092a s092c 22435 65 rfl (by decide) s092_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s092
  have s093 := seven_step h0 h1 hF z s093a s093c 22565 65 rfl (by decide) s093_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s093
  have s094 := seven_step h0 h1 hF z s094a s094c 22695 65 rfl (by decide) s094_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s094
  have s095 := seven_step h0 h1 hF z s095a s095c 22825 65 rfl (by decide) s095_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s095
  have s096 := seven_step h0 h1 hF z s096a s096c 22906 16 rfl (by decide) s096_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s096
  exact s096

theorem seven_part5 (lo : (22930 : ℝ) ≤ 42000 * n) : (29370 : ℝ) < 42000 * n := by
  have s097 := seven_step h0 h1 hF z s097a s097c 22934 4 rfl (by decide) s097_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s097
  have s098 := seven_step h0 h1 hF z s098a s098c 22946 10 rfl (by decide) s098_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s098
  have s099 := seven_step h0 h1 hF z s099a s099c 22987 34 rfl (by decide) s099_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s099
  have s100 := seven_step h0 h1 hF z s100a s100c 23085 65 rfl (by decide) s100_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s100
  have s101 := seven_step h0 h1 hF z s101a s101c 23215 65 rfl (by decide) s101_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s101
  have s102 := seven_step h0 h1 hF z s102a s102c 23410 130 rfl (by decide) s102_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s102
  have s103 := seven_step h0 h1 hF z s103a s103c 23670 130 rfl (by decide) s103_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s103
  have s104 := seven_step h0 h1 hF z s104a s104c 24000 200 rfl (by decide) s104_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s104
  have s105 := seven_step h0 h1 hF z s105a s105c 24375 175 rfl (by decide) s105_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s105
  have s106 := seven_step h0 h1 hF z s106a s106c 24725 175 rfl (by decide) s106_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s106
  have s107 := seven_step h0 h1 hF z s107a s107c 25200 300 rfl (by decide) s107_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s107
  have s108 := seven_step h0 h1 hF z s108a s108c 25775 275 rfl (by decide) s108_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s108
  have s109 := seven_step h0 h1 hF z s109a s109c 26325 275 rfl (by decide) s109_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s109
  have s110 := seven_step h0 h1 hF z s110a s110c 26875 275 rfl (by decide) s110_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s110
  have s111 := seven_step h0 h1 hF z s111a s111c 27287 139 rfl (by decide) s111_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s111
  have s112 := seven_step h0 h1 hF z s112a s112c 27562 139 rfl (by decide) s112_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s112
  have s113 := seven_step h0 h1 hF z s113a s113c 28000 300 rfl (by decide) s113_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s113
  have s114 := seven_step h0 h1 hF z s114a s114c 28425 125 rfl (by decide) s114_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s114
  have s115 := seven_step h0 h1 hF z s115a s115c 28675 125 rfl (by decide) s115_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s115
  have s116 := seven_step h0 h1 hF z s116a s116c 28925 125 rfl (by decide) s116_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s116
  have s117 := seven_step h0 h1 hF z s117a s117c 29175 125 rfl (by decide) s117_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s117
  have s118 := seven_step h0 h1 hF z s118a s118c 29331 31 rfl (by decide) s118_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s118
  have s119 := seven_step h0 h1 hF z s119a s119c 29365 5 rfl (by decide) s119_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s119
  exact s119

theorem seven_part6 (lo : (29377 : ℝ) ≤ 42000 * n) : (37003 : ℝ) < 42000 * n := by
  have s120 := seven_step h0 h1 hF z s120a s120c 29385 8 rfl (by decide) s120_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s120
  have s121 := seven_step h0 h1 hF z s121a s121c 29409 16 rfl (by decide) s121_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s121
  have s122 := seven_step h0 h1 hF z s122a s122c 29487 64 rfl (by decide) s122_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s122
  have s123 := seven_step h0 h1 hF z s123a s123c 29675 125 rfl (by decide) s123_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s123
  have s124 := seven_step h0 h1 hF z s124a s124c 30000 200 rfl (by decide) s124_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s124
  have s125 := seven_step h0 h1 hF z s125a s125c 30331 131 rfl (by decide) s125_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s125
  have s126 := seven_step h0 h1 hF z s126a s126c 30593 133 rfl (by decide) s126_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s126
  have s127 := seven_step h0 h1 hF z s127a s127c 30987 264 rfl (by decide) s127_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s127
  have s128 := seven_step h0 h1 hF z s128a s128c 31500 250 rfl (by decide) s128_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s128
  have s129 := seven_step h0 h1 hF z s129a s129c 32008 258 rfl (by decide) s129_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s129
  have s130 := seven_step h0 h1 hF z s130a s130c 32524 260 rfl (by decide) s130_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s130
  have s131 := seven_step h0 h1 hF z s131a s131c 32912 129 rfl (by decide) s131_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s131
  have s132 := seven_step h0 h1 hF z s132a s132c 33170 131 rfl (by decide) s132_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s132
  have s133 := seven_step h0 h1 hF z s133a s133c 33600 300 rfl (by decide) s133_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s133
  have s134 := seven_step h0 h1 hF z s134a s134c 34112 214 rfl (by decide) s134_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s134
  have s135 := seven_step h0 h1 hF z s135a s135c 34537 214 rfl (by decide) s135_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s135
  have s136 := seven_step h0 h1 hF z s136a s136c 35000 250 rfl (by decide) s136_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s136
  have s137 := seven_step h0 h1 hF z s137a s137c 35475 225 rfl (by decide) s137_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s137
  have s138 := seven_step h0 h1 hF z s138a s138c 36000 300 rfl (by decide) s138_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s138
  have s139 := seven_step h0 h1 hF z s139a s139c 36425 125 rfl (by decide) s139_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s139
  have s140 := seven_step h0 h1 hF z s140a s140c 36675 125 rfl (by decide) s140_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s140
  have s141 := seven_step h0 h1 hF z s141a s141c 36862 64 rfl (by decide) s141_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s141
  have s142 := seven_step h0 h1 hF z s142a s142c 36956 31 rfl (by decide) s142_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s142
  have s143 := seven_step h0 h1 hF z s143a s143c 36994 9 rfl (by decide) s143_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s143
  exact s143

theorem seven_part7 (lo : (37010 : ℝ) ≤ 42000 * n) : (42200 : ℝ) < 42000 * n := by
  have s144 := seven_step h0 h1 hF z s144a s144c 37014 4 rfl (by decide) s144_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s144
  have s145 := seven_step h0 h1 hF z s145a s145c 37034 16 rfl (by decide) s145_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s145
  have s146 := seven_step h0 h1 hF z s146a s146c 37112 64 rfl (by decide) s146_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s146
  have s147 := seven_step h0 h1 hF z s147a s147c 37237 64 rfl (by decide) s147_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s147
  have s148 := seven_step h0 h1 hF z s148a s148c 37425 125 rfl (by decide) s148_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s148
  have s149 := seven_step h0 h1 hF z s149a s149c 37675 125 rfl (by decide) s149_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s149
  have s150 := seven_step h0 h1 hF z s150a s150c 37925 125 rfl (by decide) s150_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s150
  have s151 := seven_step h0 h1 hF z s151a s151c 38175 125 rfl (by decide) s151_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s151
  have s152 := seven_step h0 h1 hF z s152a s152c 38425 125 rfl (by decide) s152_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s152
  have s153 := seven_step h0 h1 hF z s153a s153c 38675 125 rfl (by decide) s153_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s153
  have s154 := seven_step h0 h1 hF z s154a s154c 38925 125 rfl (by decide) s154_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s154
  have s155 := seven_step h0 h1 hF z s155a s155c 39175 125 rfl (by decide) s155_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s155
  have s156 := seven_step h0 h1 hF z s156a s156c 39425 125 rfl (by decide) s156_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s156
  have s157 := seven_step h0 h1 hF z s157a s157c 39675 125 rfl (by decide) s157_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s157
  have s158 := seven_step h0 h1 hF z s158a s158c 39925 125 rfl (by decide) s158_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s158
  have s159 := seven_step h0 h1 hF z s159a s159c 40175 125 rfl (by decide) s159_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s159
  have s160 := seven_step h0 h1 hF z s160a s160c 40425 125 rfl (by decide) s160_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s160
  have s161 := seven_step h0 h1 hF z s161a s161c 40675 125 rfl (by decide) s161_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s161
  have s162 := seven_step h0 h1 hF z s162a s162c 40925 125 rfl (by decide) s162_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s162
  have s163 := seven_step h0 h1 hF z s163a s163c 41112 64 rfl (by decide) s163_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s163
  have s164 := seven_step h0 h1 hF z s164a s164c 41237 64 rfl (by decide) s164_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s164
  have s165 := seven_step h0 h1 hF z s165a s165c 41362 64 rfl (by decide) s165_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s165
  have s166 := seven_step h0 h1 hF z s166a s166c 41487 64 rfl (by decide) s166_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s166
  have s167 := seven_step h0 h1 hF z s167a s167c 41581 31 rfl (by decide) s167_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s167
  have s168 := seven_step h0 h1 hF z s168a s168c 41643 33 rfl (by decide) s168_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s168
  have s169 := seven_step h0 h1 hF z s169a s169c 41706 31 rfl (by decide) s169_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s169
  have s170 := seven_step h0 h1 hF z s170a s170c 41752 17 rfl (by decide) s170_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s170
  have s171 := seven_step h0 h1 hF z s171a s171c 41784 16 rfl (by decide) s171_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s171
  have s172 := seven_step h0 h1 hF z s172a s172c 42000 200 rfl (by decide) s172_ok (by norm_num)
    (by push_cast; linarith)
  norm_num at s172
  exact s172

/-- **C₇ can vanish only in six short intervals.** -/
theorem cSeven_zero : (4098 < 42000 * n ∧ 42000 * n < 4104) ∨
    (12364 < 42000 * n ∧ 42000 * n < 12371) ∨
    (22191 < 42000 * n ∧ 42000 * n < 22199) ∨
    (22922 < 42000 * n ∧ 42000 * n < 22930) ∨
    (29370 < 42000 * n ∧ 42000 * n < 29377) ∨
    (37003 < 42000 * n ∧ 42000 * n < 37010) := by
  have a1 := seven_part1 h0 h1 hF z (by linarith)
  rcases lt_or_ge (42000 * n) 4104 with g1 | g1
  · exact Or.inl ⟨a1, g1⟩
  have a2 := seven_part2 h0 h1 hF z g1
  rcases lt_or_ge (42000 * n) 12371 with g2 | g2
  · exact Or.inr (Or.inl ⟨a2, g2⟩)
  have a3 := seven_part3 h0 h1 hF z g2
  rcases lt_or_ge (42000 * n) 22199 with g3 | g3
  · exact Or.inr (Or.inr (Or.inl ⟨a3, g3⟩))
  have a4 := seven_part4 h0 h1 hF z g3
  rcases lt_or_ge (42000 * n) 22930 with g4 | g4
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a4, g4⟩)))
  have a5 := seven_part5 h0 h1 hF z g4
  rcases lt_or_ge (42000 * n) 29377 with g5 | g5
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a5, g5⟩))))
  have a6 := seven_part6 h0 h1 hF z g5
  rcases lt_or_ge (42000 * n) 37010 with g6 | g6
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨a6, g6⟩)))))
  have a7 := seven_part7 h0 h1 hF z g6
  linarith

end

end FHTZeros
