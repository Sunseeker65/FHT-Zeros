import FHTZeros.FarModel
import FHTZeros.FiveProgram
import FHTZeros.NearInt
import FHTZeros.FiveNumber

/-!
# The scaled functions

The program works with T = 3/4 as unit of time. A function with k letters is divided by T^((n+1)k):
`ht n k f s` = f(T s) / T^((n+1)k). `NI`, `FI`, `SI`: a program object stands for the scaled function near
the bang, far out, or for the scaled number.
-/

namespace FHTZeros.TM
open Polynomial Set MeasureTheory Filter Topology FHTNum
set_option linter.unusedVariables false

variable {n v l l' : ℝ} {k k' : ℕ} {S S' S'' : ℕ → ℕ → Prop} {f g h : ℝ → ℝ} {p : Pl}

noncomputable def mu4 (n : ℝ) : ℝ := (3 / 4 : ℝ) ^ (n + 1)
noncomputable def ht (n : ℝ) (k : ℕ) (f : ℝ → ℝ) (s : ℝ) : ℝ := f (3 / 4 * s) / mu4 n ^ k

theorem mu4_pos (n : ℝ) : 0 < mu4 n := Real.rpow_pos_of_pos (by norm_num) _

theorem ht_mul (n : ℝ) (k k' : ℕ) (f g : ℝ → ℝ) (s : ℝ) :
    ht n k f s * ht n k' g s = ht n (k + k') (fun t => f t * g t) s := by
  unfold ht
  rw [div_mul_div_comm, pow_add]

theorem ht_cont (hf : Continuous f) (n : ℝ) (k : ℕ) : Continuous (ht n k f) :=
  (hf.comp (continuous_const.mul continuous_id)).div_const _

theorem pow_T (hs : 0 ≤ s) (n : ℝ) : (3 / 4 * s) ^ n * (3 / 4) = mu4 n * s ^ n := by
  unfold mu4
  rw [Real.mul_rpow (by norm_num) hs, Real.rpow_add_one (by norm_num)]
  ring

theorem ht_prim (n : ℝ) (k : ℕ) {F G : ℝ → ℝ} (hG : ∀ t, G t = ∫ y in (0 : ℝ)..t, F y)
    (hF : ∀ y, F y = y ^ n * f y) {s : ℝ} (hs : 0 ≤ s) :
    ht n (k + 1) G s = ∫ y in (0 : ℝ)..s, y ^ (1 - 1) * (y ^ n) ^ 1 * ht n k f y := by
  have m0 := mu4_pos n
  have a := intervalIntegral.integral_comp_mul_left (a := 0) (b := s) F (c := (3 / 4 : ℝ)) (by norm_num)
  rw [mul_zero] at a
  have b : ∫ y in (0 : ℝ)..s, y ^ (1 - 1) * (y ^ n) ^ 1 * ht n k f y =
      ∫ y in (0 : ℝ)..s, 3 / 4 / mu4 n ^ (k + 1) * F (3 / 4 * y) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hs] at hy
    show y ^ (1 - 1) * (y ^ n) ^ 1 * (f (3 / 4 * y) / mu4 n ^ k) = 3 / 4 / mu4 n ^ (k + 1) * F (3 / 4 * y)
    rw [hF, pow_succ (mu4 n) k]
    have := pow_T hy.1 n
    generalize f (3 / 4 * y) = u
    generalize (3 / 4 * y) ^ n = w at this ⊢
    field_simp
    linear_combination (-4 * u) * this
  rw [b, intervalIntegral.integral_const_mul, a, ht, hG, smul_eq_mul]
  field_simp

theorem ht_der (n : ℝ) (k : ℕ) {a b s : ℝ} (hs : 0 ≤ s)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (a * f t + b * (t ^ n * g t)) t) :
    HasDerivAt (ht n (k + 1) f) (3 / 4 * a * ht n (k + 1) f s + b * (s ^ n * ht n k g s)) s := by
  have m0 := mu4_pos n
  have i : HasDerivAt (fun s : ℝ => 3 / 4 * s) (3 / 4 * 1) s := (hasDerivAt_id s).const_mul (3 / 4)
  have c := ((hd (3 / 4 * s) (by positivity)).comp s i).div_const (mu4 n ^ (k + 1))
  refine c.congr_deriv ?_
  unfold ht
  have := pow_T hs n
  rw [pow_succ (mu4 n) k]
  generalize f (3 / 4 * s) = u
  generalize g (3 / 4 * s) = u'
  generalize (3 / 4 * s) ^ n = w at this ⊢
  field_simp
  linear_combination (4 * b * u') * this

theorem ht_lim (n : ℝ) (k : ℕ) (hf : Po f) :
    Tendsto (fun s => Real.exp (-(3 / 2) * s) * ht n k f s) atTop (𝓝 0) := by
  have a := (hf.tendsto.comp (tendsto_id.const_mul_atTop (show (0 : ℝ) < 3 / 4 by norm_num))).div_const
    (mu4 n ^ k)
  rw [zero_div] at a
  refine a.congr fun s => ?_
  show Real.exp (-(2 * (3 / 4 * s))) * f (3 / 4 * s) / _ = _ * (f (3 / 4 * s) / _)
  rw [show -(2 * (3 / 4 * s)) = -(3 / 2) * s by ring, mul_div_assoc]

theorem ht_prim3 (n : ℝ) (k : ℕ) {F G : ℝ → ℝ} (hG : ∀ t, G t = ∫ y in (0 : ℝ)..t, F y)
    (hF : ∀ y, 0 ≤ y → F y = y ^ 2 * (y ^ n) ^ 3 * f y) {s : ℝ} (hs : 0 ≤ s) :
    ht n (k + 3) G s = ∫ y in (0 : ℝ)..s, y ^ (3 - 1) * (y ^ n) ^ 3 * ht n k f y := by
  have m0 := mu4_pos n
  have a := intervalIntegral.integral_comp_mul_left (a := 0) (b := s) F (c := (3 / 4 : ℝ)) (by norm_num)
  rw [mul_zero] at a
  have b : ∫ y in (0 : ℝ)..s, y ^ (3 - 1) * (y ^ n) ^ 3 * ht n k f y =
      ∫ y in (0 : ℝ)..s, 3 / 4 / mu4 n ^ (k + 3) * F (3 / 4 * y) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hs] at hy
    show y ^ 2 * (y ^ n) ^ 3 * (f (3 / 4 * y) / mu4 n ^ k) = 3 / 4 / mu4 n ^ (k + 3) * F (3 / 4 * y)
    have y0 := hy.1
    rw [hF _ (by positivity), pow_add (mu4 n) k 3]
    have := congrArg (fun x : ℝ => x ^ 3) (pow_T y0 n)
    simp only [mul_pow] at this
    generalize f (3 / 4 * y) = u
    generalize (3 / 4 * y) ^ n = w at this ⊢
    field_simp
    linear_combination (-64 * u * y ^ 2) * this
  rw [b, intervalIntegral.integral_const_mul, a, ht, hG, smul_eq_mul]
  field_simp

/-- The factor t^(2n+2) belongs to the units. -/
theorem ht_shift (n : ℝ) (k : ℕ) (g : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ht n (k + 2) (fun t => t ^ (2 * n + 2) * g t) s = s ^ (2 * n + 2) * ht n k g s := by
  have m0 := mu4_pos n
  have e : (3 / 4 * s) ^ (2 * n + 2) = mu4 n ^ 2 * s ^ (2 * n + 2) := by
    rw [Real.mul_rpow (by norm_num) hs, mu4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 2
    push_cast
    ring
  show (3 / 4 * s) ^ (2 * n + 2) * g (3 / 4 * s) / mu4 n ^ (k + 2) = s ^ (2 * n + 2) * (g (3 / 4 * s) / mu4 n ^ k)
  rw [e, pow_add]
  field_simp

/-! ### Near the bang -/

def NI (n v : ℝ) (k : ℕ) (S : ℕ → ℕ → Prop) (m : Nm) (f : ℝ → ℝ) : Prop := m.Is n v S (ht n k f)
def FI (n v l : ℝ) (k : ℕ) (m : Fm) (f : ℝ → ℝ) : Prop := m.Is v l (ht n k f)
def SI (n v : ℝ) (k : ℕ) (s : Sc) (a : ℝ) : Prop := s.Is v (a / mu4 n ^ k)

theorem NI.congr {m : Nm} (a : NI n v k S m f) (e : ∀ t, 0 ≤ t → f t = g t) : NI n v k S m g :=
  Nm.Is.congr a fun s s0 _ => by
    unfold ht
    rw [e _ (by linarith)]

theorem NI.mono {m : Nm} (a : NI n v k S m f) (e : ∀ j i, S j i → S' j i) : NI n v k S' m f :=
  Nm.Is.mono a e

theorem NI.low {m : Nm} {a b c : ℕ} (h : NI n v k (Cl a b) m f) (e : c ≤ a) : NI n v k (Cl c b) m f :=
  h.mono fun _ _ q => ⟨e.trans q.1, q.2⟩

theorem NI.add (hv : |v| ≤ 1) {a b : Nm} (ha : NI n v k S a f) (hb : NI n v k S b g) :
    NI n v k S (a.add b) fun t => f t + g t :=
  (Nm.Is.add hv ha hb).congr fun s _ _ => by
    unfold ht
    ring

theorem NI.sm (hv : |v| ≤ 1) {a : Nm} (c : ℤ) (ha : NI n v k S a f) :
    NI n v k S (a.sm c) fun t => c * f t :=
  (Nm.Is.sm hv c ha).congr fun s _ _ => by
    unfold ht
    ring

theorem NI.cst (hv : |v| ≤ 1) {c : Sc} {a : ℝ} (h : SI n v k c a) : NI n v k (Cl 0 0) (Nm.cst c) fun _ => a :=
  Nm.is_cst hv h ⟨le_rfl, le_rfl⟩

theorem NI.mul (hn : 0 < n) (hv : |v| ≤ 1) {x y : Nm} {a b c d : ℕ} (hx : NI n v k (Cl a b) x f)
    (hy : NI n v k' (Cl c d) y g) : NI n v (k + k') (Cl (a + c) (b + d)) (x.mul y) fun t => f t * g t :=
  (Nm.Is.mul (S'' := Cl (a + c) (b + d)) hn hv hx hy fun _ _ _ _ h1 h2 => h1.mul h2).congr fun s _ _ =>
    ht_mul n k k' f g s

theorem NI.sc (hn : 0 < n) (hv : |v| ≤ 1) {x : Nm} {c : Sc} {a : ℝ} (hc : SI n v k' c a) (hx : NI n v k S x f) :
    NI n v (k' + k) S (x.sc c) fun t => a * f t :=
  (Nm.Is.sc hn hv hc hx).congr fun s _ _ => by
    unfold ht
    rw [div_mul_div_comm, pow_add]

theorem NI.pr (hn : 0 < n) (hv : |v| ≤ 1) (hp : p.At n v) {x : Nm} {a : ℕ} (hx : NI n v k (Cl a 0) x f)
    (hf : Continuous f) {F G : ℝ → ℝ} (hG : ∀ t, G t = ∫ y in (0 : ℝ)..t, F y)
    (hF : ∀ y, F y = y ^ n * f y) : NI n v (k + 1) (Cl (a + 1) 0) (x.pr p 1) G :=
  (Nm.Is.pr (S' := Cl (a + 1) 0) hn hv hp 1 (by unfold jJ; norm_num) hx (ht_cont hf n k) fun _ _ q => by
    obtain ⟨q1, q2⟩ := q
    constructor <;> omega).congr fun s s0 _ => (ht_prim n k hG hF s0).symm

theorem NI.pr3 (hn : 0 < n) (hv : |v| ≤ 1) (hp : p.At n v) {x : Nm} {a : ℕ} (hx : NI n v k (Cl a 0) x f)
    (hf : Continuous f) {F G : ℝ → ℝ} (hG : ∀ t, G t = ∫ y in (0 : ℝ)..t, F y)
    (hF : ∀ y, 0 ≤ y → F y = y ^ 2 * (y ^ n) ^ 3 * f y) : NI n v (k + 3) (Cl (a + 3) 0) (x.pr p 3) G :=
  (Nm.Is.pr (S' := Cl (a + 3) 0) hn hv hp 3 (by unfold jJ; norm_num) hx (ht_cont hf n k) fun _ _ q => by
    obtain ⟨q1, q2⟩ := q
    constructor <;> omega).congr fun s s0 _ => (ht_prim3 n k hG hF s0).symm

theorem NI.at1 (hv : |v| ≤ 1) {x : Nm} (hx : NI n v k S x f) : SI n v k x.at1 (f (3 / 4)) :=
  (Nm.Is.at1 hv hx).congr (by
    unfold ht
    rw [mul_one])

/-! ### Numbers -/

theorem SI.congr {c : Sc} {a b : ℝ} (h : SI n v k c a) (e : a = b) : SI n v k c b := e ▸ h

theorem SI.add (hv : |v| ≤ 1) {c d : Sc} {a b : ℝ} (h : SI n v k c a) (h' : SI n v k d b) :
    SI n v k (c.add d) (a + b) := (Sc.Is.add hv h h').congr (add_div _ _ _).symm

theorem SI.sm (hv : |v| ≤ 1) {c : Sc} {a : ℝ} (m : ℤ) (h : SI n v k c a) : SI n v k (c.sm m) (m * a) :=
  (Sc.Is.sm hv m h).congr (mul_div_assoc _ _ _).symm

theorem SI.mul (hv : |v| ≤ 1) {c d : Sc} {a b : ℝ} (h : SI n v k c a) (h' : SI n v k' d b) :
    SI n v (k + k') (c.mul d) (a * b) := (Sc.Is.mul hv h h').congr (by rw [div_mul_div_comm, pow_add])

theorem SI.of {c : Sc} {a : ℝ} (h : c.Is v a) : SI n v 0 c a := Sc.Is.congr h (by rw [pow_zero, div_one])

/-! ### Far out -/

theorem FI.congr {m : Fm} (a : FI n v l k m f) (e : ∀ t, 0 ≤ t → f t = g t) : FI n v l k m g :=
  Fm.Is.congr a fun s s1 => by
    unfold ht
    rw [e _ (by linarith)]

theorem FI.pw {m : Fm} (a : FI n v l k m f) (e : l = l') : FI n v l' k m f := e ▸ a

theorem FI.shift {m : Fm} (a : FI n v l k m f) :
    FI n v (l + (2 * n + 2)) (k + 2) m fun t => t ^ (2 * n + 2) * f t := fun q s hs z hz hX => by
  have h := a q s hs z hz hX
  have s0 : 0 < s := one_pos.trans_le hs
  rw [ht_shift n k f s0.le, Real.rpow_add s0 l]
  have := (Real.rpow_pos_of_pos s0 (2 * n + 2)).ne'
  rwa [show s ^ (2 * n + 2) * ht n k f s / (s ^ l * s ^ (2 * n + 2)) = ht n k f s / s ^ l by field_simp]

theorem FI.add (hv : |v| ≤ 1) {a b : Fm} (ha : FI n v l k a f) (hb : FI n v l k b g) :
    FI n v l k (a.add b) fun t => f t + g t :=
  (Fm.Is.add hv ha hb).congr fun s _ => by
    unfold ht
    ring

theorem FI.sm (hv : |v| ≤ 1) {a : Fm} (c : ℤ) (ha : FI n v l k a f) :
    FI n v l k (a.sm c) fun t => c * f t :=
  (Fm.Is.sm hv c ha).congr fun s _ => by
    unfold ht
    ring

theorem FI.sc (hv : |v| ≤ 1) {x : Fm} {c : Sc} {a : ℝ} (hc : SI n v k' c a) (hx : FI n v l k x f) :
    FI n v l (k' + k) (x.sc c) fun t => a * f t :=
  (Fm.Is.sc hv hc hx).congr fun s _ => by
    unfold ht
    rw [div_mul_div_comm, pow_add]

theorem FI.mul (hv : |v| ≤ 1) {a b : Fm} (ha : FI n v l k a f) (hb : FI n v l' k' b g) :
    FI n v (l + l') (k + k') (a.mul b) fun t => f t * g t :=
  (Fm.Is.mul hv ha hb).congr fun s _ => ht_mul n k k' f g s

theorem FI.at1 {a : Fm} (ha : FI n v l k a f) : SI n v k a.at1 (f (3 / 4)) :=
  (Fm.Is.at1 ha).congr (by
    unfold ht
    rw [mul_one])

theorem FI.tl (hv : |v| ≤ 1) (hp : p.At n v) {ka kb : ℕ} {A : List V4} {G : Fm} (hG : FI n v l k G g)
    (hk : (ka : ℝ) * n + kb = l + n) (hd : ∀ t, 0 ≤ t → HasDerivAt f (2 * f t - t ^ n * g t) t) (hf : Po f) :
    FI n v (l + n) (k + 1) (Fm.tl p ka kb A G) f :=
  Fm.Is.tl hv hp hG hk (fun s hs => (ht_der (g := g) (a := 2) (b := -1) n k (zero_le_one.trans hs) fun t t0 =>
    (hd t t0).congr_deriv (by ring)).congr_deriv (by ring)) (ht_lim n (k + 1) hf)

theorem FI.lg (hv : |v| ≤ 1) (hp : p.At n v) {ka kb : ℕ} {A : List V4} {G : Fm} (hG : FI n v l k G g)
    (hk : (ka : ℝ) * n + kb = l + n) (k0 : 0 ≤ l + n) {f1 : Sc} (h1 : SI n v (k + 1) f1 (f (3 / 4)))
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (t ^ n * g t - 2 * f t) t) :
    FI n v (l + n) (k + 1) (Fm.lg p ka kb A G f1) f :=
  Fm.Is.lg hv hp hG hk k0 (Sc.Is.congr h1 (by
    unfold ht
    rw [mul_one])) fun s hs => (ht_der (g := g) (a := -2) (b := 1) n k (zero_le_one.trans hs) fun t t0 =>
    (hd t t0).congr_deriv (by ring)).congr_deriv (by ring)

theorem FI.pr (hv : |v| ≤ 1) (hn : 0 < n) (hp : p.At n v) {ka kb : ℕ} {A : List V4} {G : Fm}
    (hG : FI n v l k G g) (hk : (ka : ℝ) * n + kb = l + n + 1) {f1 : Sc} (h1 : SI n v (k + 1) f1 (f (3 / 4)))
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (t ^ n * g t) t) :
    FI n v (l + n + 1) (k + 1) (Fm.pr p ka kb A G f1) f :=
  Fm.Is.pr hv hn hp hG hk (Sc.Is.congr h1 (by
    unfold ht
    rw [mul_one])) fun s hs => (ht_der (g := g) (a := 0) (b := 1) n k (zero_le_one.trans hs) fun t t0 =>
    (hd t t0).congr_deriv (by ring)).congr_deriv (by ring)

theorem FI.one (hv : |v| ≤ 1) : FI n v 0 0 Fm.one fun _ => 1 :=
  (Fm.one_is hv).congr fun s _ => by
    unfold ht
    rw [pow_zero, div_one]

theorem FI.expF (hv : |v| ≤ 1) (hp : p.At n v) {A : List V4} {e1 : Sc} (h1 : SI n v 0 e1 (ex (3 / 4))) :
    FI n v 0 0 (expF p A e1) ex := by
  have d : ∀ s : ℝ, 1 ≤ s → HasDerivAt (ht n 0 ex) (s ^ n * (fun _ : ℝ => (0 : ℝ)) s - 3 / 2 * ht n 0 ex s) s := by
    intro s hs
    have i : HasDerivAt (fun s : ℝ => 3 / 4 * s) (3 / 4 * 1) s := (hasDerivAt_id s).const_mul (3 / 4)
    have j : HasDerivAt (fun s : ℝ => ex (3 / 4 * s)) (-2 * ex (3 / 4 * s) * (3 / 4 * 1)) s :=
      HasDerivAt.comp (h₂ := ex) (h := fun s : ℝ => 3 / 4 * s) s (FHTNum.ex_deriv _) i
    refine (j.div_const (mu4 n ^ 0)).congr_deriv ?_
    unfold ht
    ring
  have h1' : e1.Is v (ht n 0 ex 1) := by
    unfold ht
    rw [mul_one]
    exact h1
  have z := Fm.Is.lg (A := A) (G := ⟨Row.zero, true⟩) (l := -n) hv hp (ka := 0) (kb := 0) (expF_zero v (-n))
    (by simp) (by simp) h1' d
  rw [neg_add_cancel] at z
  exact z

end FHTZeros.TM
