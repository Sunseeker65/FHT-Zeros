import FHTZeros.DValue
import FHTZeros.SevenForm
import FHTZeros.SevenProgram

/-!
# The functions of the chain for C₇

`near7_is`, `seven_is`: every object that the programs `near7` and `seven` build stands for its
function. Near the bang all words of such a function have the same number of factors t^n.
-/

namespace FHTZeros.TM
open Polynomial Set MeasureTheory Filter Topology FHTNum
set_option linter.unusedVariables false

variable {n v : ℝ}

/-- Exactly k factors t^n, and not more than factors t. -/
def Em (k : ℕ) (j m : ℕ) : Prop := m = k ∧ m ≤ j

/-- Near the bang, words with exactly k factors t^n; w letters in the units. -/
abbrev EN (n v : ℝ) (w k : ℕ) (m : Nm) (f : ℝ → ℝ) : Prop := NI n v w (Em k) m f
/-- Near the bang, words without factor t^n. -/
abbrev N0 (n v : ℝ) (m : Nm) (f : ℝ → ℝ) : Prop := NI n v 0 (fun _ m => m = 0) m f

theorem EN.mul (hn : 0 < n) (hv : |v| ≤ 1) {w w' w'' k k' k'' : ℕ} {x y : Nm} {f g : ℝ → ℝ} (hx : EN n v w k x f)
    (hy : EN n v w' k' y g) (e : w + w' = w'' := by rfl) (e' : k + k' = k'' := by rfl) :
    EN n v w'' k'' (x.mul y) fun t => f t * g t := by
  subst e e'
  exact (Nm.Is.mul (S'' := Em (k + k')) hn hv hx hy fun _ _ _ _ h1 h2 => by
    obtain ⟨a, b⟩ := h1
    obtain ⟨c, d⟩ := h2
    constructor <;> omega).congr fun s _ _ => ht_mul n w w' f g s

theorem N0.mul (hn : 0 < n) (hv : |v| ≤ 1) {w : ℕ} {S : ℕ → ℕ → Prop} (hS : ∀ i j m, S j m → S (i + j) m) {x y : Nm}
    {f g : ℝ → ℝ} (hx : N0 n v x f) (hy : NI n v w S y g) : NI n v w S (x.mul y) fun t => f t * g t :=
  (Nm.Is.mul (S'' := S) hn hv hx hy fun a b c d h1 h2 => by
    have : b = 0 := h1
    subst this
    rw [zero_add]
    exact hS _ _ _ h2).congr fun s _ _ => by
      have := ht_mul n 0 w f g s
      rwa [zero_add] at this

theorem Em.up (k : ℕ) : ∀ i j m, Em k j m → Em k (i + j) m := fun i j m h => ⟨h.1, by have := h.2; omega⟩

theorem N0.pr0 (hn : 0 < n) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) {x : Nm} {f : ℝ → ℝ} (hx : N0 n v x f)
    (hf : Continuous f) {F G : ℝ → ℝ} (hG : ∀ t, G t = ∫ y in (0 : ℝ)..t, F y) (hF : ∀ y, F y = y ^ n * f y) :
    EN n v 1 1 (x.pr p 1) G :=
  (Nm.Is.pr (S' := Em 1) hn hv hp 1 (by unfold jJ; norm_num) hx (ht_cont hf n 0) fun j m q => by
    have : m = 0 := q
    constructor <;> omega).congr fun s s0 _ => (ht_prim n 0 hG hF s0).symm

/-- The integral of y^n e f. -/
theorem N0.pr (hn : 0 < n) (hv : |v| ≤ 1) {p : Pl} (hp : p.At n v) {w k w' k' : ℕ} {x y : Nm} {f g : ℝ → ℝ}
    (hx : N0 n v x f) (hy : EN n v w k y g) (hf : Continuous f) (hg : Continuous g) (e : w + 1 = w' := by rfl)
    (e' : k + 1 = k' := by rfl) : EN n v w' k' ((x.mul y).pr p 1) (B7.P1 n fun t => f t * g t) := by
  subst e e'
  have z := N0.mul hn hv (Em.up k) hx hy
  exact (Nm.Is.pr (S' := Em (k + 1)) hn hv hp 1 (by unfold jJ; norm_num) z (ht_cont (hf.mul hg) n w) fun j m q => by
    obtain ⟨q1, q2⟩ := q
    constructor <;> omega).congr fun s s0 _ => (ht_prim n w (fun t => rfl) (fun y => rfl) s0).symm

structure Near7Is (n v : ℝ) (f : Five) (w : Near7) : Prop where
  up : N0 n v f.up FHTZeros.up
  ex : N0 n v f.ex FHTNum.ex
  gam : EN n v 1 1 f.gam (gam n)
  del : EN n v 1 1 f.del (del n)
  mu : EN n v 2 2 f.mu (muu n)
  X : EN n v 2 2 w.X (B7.gX n)
  l2 : EN n v 2 2 w.l2 (B7.l2 n)
  L3 : EN n v 3 3 w.L3 (B7.L3 n)
  l3 : EN n v 3 3 w.l3 (B7.l3 n)
  n4 : EN n v 4 4 w.n4 (B7.n4 n)
  n5 : EN n v 5 5 w.n5 (B7.n5 n)
  r4 : EN n v 4 4 w.r4 (B7.r4 n)
  r5 : EN n v 5 5 w.r5 (B7.r5 n)
  M4 : EN n v 4 4 w.M4 (B7.M4 n)
  R4 : EN n v 4 4 w.R4 (B7.R4 n)
  R5 : EN n v 5 5 w.R5 (B7.R5 n)
  R6 : EN n v 6 6 w.R6 (B7.R6 n)
  c4 : EN n v 4 4 w.c4 (B7.c4 n)
  c5 : EN n v 5 5 w.c5 (B7.c5 n)
  c6 : EN n v 6 6 w.c6 (B7.c6 n)

attribute [local irreducible] Nm.pr Nm.mul Nm.add Nm.sm Nm.cst Nm.at1 Nm.exp Nm.sc Fm.tl Fm.lg Fm.pr Fm.mul Fm.add
  Fm.sm Fm.sc Fm.at1 Fm.one Fm.uu Sc.mul Sc.add Sc.sm Sc.dbl Pl.co

/-- The first functions with exact numbers of letters. -/
theorem five_exact (h0 : 0 < n) (hv : |v| ≤ 1) (c : CellA) (E : List V4) (hp : c.p.At n v) :
    N0 n v (five c E).up up ∧ N0 n v (five c E).ex ex ∧ EN n v 1 1 (five c E).gam (gam n) ∧
      EN n v 1 1 (five c E).del (del n) ∧ EN n v 2 2 (five c E).mu (muu n) := by
  have up0 : N0 n v (Nm.exp 1) up :=
    (Nm.is_exp (S := fun _ m => m = 0) hv h0 (sg := 1) (by simp) fun j => rfl).congr fun s _ _ => by
      unfold ht up
      rw [pow_zero, div_one]
      congr 1
      push_cast
      ring
  have ex0 : N0 n v (Nm.exp (-1)) ex :=
    (Nm.is_exp (S := fun _ m => m = 0) hv h0 (sg := -1) (by simp) fun j => rfl).congr fun s _ _ => by
      unfold ht ex
      rw [pow_zero, div_one]
      congr 1
      push_cast
      ring
  have g : EN n v 1 1 (five c E).gam (gam n) := N0.pr0 h0 hv hp ex0 ex_cont (fun t => rfl) fun y => mul_comm _ _
  have d : EN n v 1 1 (five c E).del (del n) := N0.pr0 h0 hv hp up0 up_cont (fun t => rfl) fun y => mul_comm _ _
  refine ⟨up0, ex0, g, d, (N0.pr h0 hv hp up0 g up_cont (gam_cont h0)).congr fun t _ => ?_⟩
  refine intervalIntegral.integral_congr fun y _ => ?_
  show y ^ n * (up y * gam n y) = up y * y ^ n * gam n y
  ring

theorem near7_is (h0 : 0 < n) (hv : |v| ≤ 1) (c : CellA) (E : List V4) (hp : c.p.At n v) :
    Near7Is n v (five c E) (near7 c.p (five c E)) := by
  obtain ⟨u, x, g, d, m⟩ := five_exact h0 hv c E hp
  generalize five c E = f at u x g d m ⊢
  have C := B7.cont7 h0
  have cg := gam_cont h0
  have cd := del_cont h0
  have cm := muu_cont h0
  have X : EN n v 2 2 (near7 c.p f).X (B7.gX n) := EN.mul h0 hv g d
  have l2 : EN n v 2 2 (near7 c.p f).l2 (B7.l2 n) := (NI.add hv X (NI.sm hv (-1) m)).congr fun t _ => by
    unfold B7.l2
    push_cast
    ring
  have L3 : EN n v 3 3 (near7 c.p f).L3 (B7.L3 n) := N0.pr h0 hv hp x X ex_cont C.X
  have l3 : EN n v 3 3 (near7 c.p f).l3 (B7.l3 n) := N0.pr h0 hv hp u X up_cont C.X
  have dX : EN n v 3 3 _ _ := EN.mul h0 hv d X
  have dm : EN n v 3 3 _ _ := EN.mul h0 hv d m
  have gl : EN n v 4 4 _ _ := EN.mul h0 hv g l3
  have Ld : EN n v 4 4 _ _ := EN.mul h0 hv L3 d
  have XX : EN n v 4 4 _ _ := EN.mul h0 hv X X
  have q3 : EN n v 3 3 (near7 c.p f).q3 (B7.q3 n) :=
    (NI.add hv (NI.sm hv 8 l3) (NI.add hv (NI.sm hv 4 dX) (NI.sm hv (-8) dm))).congr fun t _ => by
      unfold B7.q3
      push_cast
      ring
  have q4 : EN n v 4 4 (near7 c.p f).q4 (B7.q4 n) :=
    (NI.add hv (NI.sm hv (-8) (NI.add hv gl Ld)) (NI.sm hv 4 XX)).congr fun t _ => by
      unfold B7.q4
      push_cast
      ring
  have n4 : EN n v 4 4 (near7 c.p f).n4 (B7.n4 n) := N0.pr h0 hv hp x q3 ex_cont C.q3
  have n5 : EN n v 5 5 (near7 c.p f).n5 (B7.n5 n) := N0.pr h0 hv hp x q4 ex_cont C.q4
  have r4 : EN n v 4 4 (near7 c.p f).r4 (B7.r4 n) := N0.pr h0 hv hp u q3 up_cont C.q3
  have r5 : EN n v 5 5 (near7 c.p f).r5 (B7.r5 n) := N0.pr h0 hv hp u q4 up_cont C.q4
  have gX : EN n v 3 3 _ _ := EN.mul h0 hv g X
  have gm : EN n v 3 3 _ _ := EN.mul h0 hv g m
  have m4 : EN n v 3 3 _ (B7.h4 n) :=
    (NI.add hv (NI.sm hv 4 gX) (NI.sm hv (-8) (NI.add hv gm L3))).congr fun t _ => by
      unfold B7.h4
      push_cast
      ring
  have M4 : EN n v 4 4 (near7 c.p f).M4 (B7.M4 n) := N0.pr h0 hv hp u m4 up_cont C.h4
  have Xm : EN n v 4 4 _ _ := EN.mul h0 hv X m
  have mm : EN n v 4 4 _ _ := EN.mul h0 hv m m
  have S : EN n v 4 4 _ (B7.S4 n) := (NI.add hv (NI.add hv (NI.sm hv 2 XX) (NI.sm hv 8 (NI.add hv Xm (NI.sm hv (-1) mm))))
    (NI.add hv (NI.sm hv (-8) gl) (NI.sm hv (-1) M4))).congr fun t _ => by
      unfold B7.S4
      push_cast
      ring
  have R4 : EN n v 4 4 (near7 c.p f).R4 (B7.R4 n) :=
    (NI.add hv S (NI.add hv (NI.sm hv (-8) Ld) (NI.sm hv 2 n4))).congr fun t _ => by
      unfold B7.R4
      push_cast
      ring
  have gS : EN n v 5 5 _ _ := EN.mul h0 hv g (NI.add hv S n4)
  have LX : EN n v 5 5 _ _ := EN.mul h0 hv L3 X
  have R5 : EN n v 5 5 (near7 c.p f).R5 (B7.R5 n) :=
    (NI.add hv (NI.sm hv (-2) gS) (NI.add hv (NI.sm hv 16 LX) (NI.sm hv 2 n5))).congr fun t _ => by
      unfold B7.R5
      push_cast
      ring
  have a6 : EN n v 6 6 _ _ := EN.mul h0 hv L3 (NI.add hv (NI.sm hv 8 L3) (NI.add hv (NI.sm hv 16 gm) (NI.sm hv (-24) gX)))
  have ll : EN n v 4 4 _ _ := EN.mul h0 hv l2 l2
  have b5 : EN n v 5 5 _ _ := EN.mul h0 hv g (NI.add hv S (NI.sm hv 8 ll))
  have b6 : EN n v 6 6 _ _ := EN.mul h0 hv g (NI.add hv b5 (NI.sm hv (-2) n5))
  have R6 : EN n v 6 6 (near7 c.p f).R6 (B7.R6 n) := (NI.add hv a6 b6).congr fun t _ => by
    unfold B7.R6
    push_cast
    ring
  have a4 : EN n v 4 4 _ _ := EN.mul h0 hv d (NI.add hv (NI.sm hv 16 l3) (NI.sm hv (-8) dm))
  have c4 : EN n v 4 4 (near7 c.p f).c4 (B7.c4 n) := (NI.add hv a4 (NI.sm hv (-2) r4)).congr fun t _ => by
    unfold B7.c4
    push_cast
    ring
  have a5 : EN n v 5 5 _ _ := EN.mul h0 hv d
    (NI.add hv (NI.sm hv 16 Xm) (NI.add hv (NI.sm hv (-8) Ld) (NI.sm hv 2 n4)))
  have gr : EN n v 5 5 _ _ := EN.mul h0 hv g r4
  have lx : EN n v 5 5 _ _ := EN.mul h0 hv l3 (NI.add hv X m)
  have c5 : EN n v 5 5 (near7 c.p f).c5 (B7.c5 n) := (NI.add hv (NI.add hv a5 (NI.sm hv 2 gr))
    (NI.add hv (NI.sm hv (-16) lx) (NI.sm hv (-2) r5))).congr fun t _ => by
      unfold B7.c5
      push_cast
      ring
  have e6 : EN n v 6 6 _ _ := EN.mul h0 hv L3 (NI.add hv dX (NI.sm hv (-1) l3))
  have f6 : EN n v 6 6 _ _ := EN.mul h0 hv X (NI.add hv (NI.sm hv 16 gl) (NI.sm hv (-8) XX))
  have g6 : EN n v 6 6 _ _ := EN.mul h0 hv d n5
  have h6 : EN n v 6 6 _ _ := EN.mul h0 hv g r5
  have c6 : EN n v 6 6 (near7 c.p f).c6 (B7.c6 n) := (NI.add hv (NI.add hv (NI.sm hv 16 e6) f6)
    (NI.sm hv 2 (NI.add hv g6 h6))).congr fun t _ => by
      unfold B7.c6
      push_cast
      ring
  exact ⟨u, x, g, d, m, X, l2, L3, l3, n4, n5, r4, r5, M4, R4, R5, R6, c4, c5, c6⟩

/-! ### The functions of order 7 -/

structure SevenIs (n v : ℝ) (g : Seven) : Prop where
  n7 : NI n v 7 (Cl 5 0) g.n7 (B7.n7 n)
  l5 : FI n v (5 * n) 5 g.l5 (FHTNum.lg n)
  m2 : FI n v (4 * n + 2) 4 g.m2 (mTwo n)
  t7 : FI n v (7 * n) 7 g.t7 (ts n)
  I7 : SI n v 7 g.I7 (gSeven n)
  x4 : SI n v 0 g.x4 (Real.cos (2 * (Real.pi * n)))
  x8 : SI n v 0 g.x8 (Real.cos (4 * (Real.pi * n)))
  x10 : SI n v 0 g.x10 (Real.cos (5 * (Real.pi * n)))
  K2 : SI n v 2 g.K2 (Kg n * Kg n)
  K3 : SI n v 3 g.K3 (Kg n * Kg n * Kg n)

/-- `cF` without its factor t^n. -/
noncomputable def cS (n t : ℝ) : ℝ := 16 * (lead n t * (lagg n t + -1 * (av n t * Bg n t * Bg n t))) +
  8 * (av n t * Bg n t * (av n t * Bg n t * (av n t * Bg n t) + -2 * (av n t * lagg n t))) +
  -2 * (av n t * FHTNum.lg n t + Bg n t * tl n t)

theorem cS_eq (n t : ℝ) : FHTNum.cF n t = t ^ n * cS n t := by
  unfold FHTNum.cF cS
  ring

theorem Fm.uu_is (hv : |v| ≤ 1) : Fm.uu.Is v 1 fun _ => 1 := by
  unfold Fm.uu
  refine mkA_is hv rfl fun _ s hs => le_of_eq ?_
  have s0 : s ≠ 0 := by linarith
  rw [chE, chE, chE_zero]
  simp only [add_zero, Real.rpow_one]
  simp only [cc, ev4]
  unfold dD
  push_cast
  rw [abs_eq_zero]
  field_simp
  ring

theorem FI.uu (hv : |v| ≤ 1) {k : ℕ} {l l' : ℝ} {x : Fm} {f : ℝ → ℝ} (h : FI n v l k x f) (e : 1 + l = l') :
    FI n v l' k (Fm.uu.mul x) f := by
  subst e
  exact (Fm.Is.mul hv (Fm.uu_is hv) h).congr fun s _ => one_mul _

theorem seven_is (h0 : 0 < n) (h1 : n < 1) (hv : |v| ≤ 1) (c : CellA) (E : List V4) (hp : c.p.At n v)
    (hR : 0 < c.p.R) (d : CellS) :
    SevenIs n v (seven c.p (five c E) (near7 c.p (five c E)) d) := by
  have F := five_is h0 h1 hv c E hp hR
  have W := near7_is h0 hv c E hp
  generalize five c E = f at F W ⊢
  generalize near7 c.p f = w at W ⊢
  have C := B7.cont7 h0
  have K2 : SI n v 2 (seven c.p f w d).K2 (Kg n * Kg n) := SI.mu hv F.K F.K
  have K3 : SI n v 3 (seven c.p f w d).K3 (Kg n * Kg n * Kg n) := SI.mu hv K2 F.K
  have e1 : SI n v 0 _ (ex (5 / 4)) := F.ex.at1 hv
  have lo : ∀ {w k k' : ℕ} {m : Nm} {φ : ℝ → ℝ}, EN n v w k m φ → k' ≤ k → NI n v w (Cl k' 0) m φ :=
    fun h l => h.mono fun j i q => ⟨by rw [q.1]; exact l, q.2⟩
  have scc : ∀ {w k k' : ℕ} {S : ℕ → ℕ → Prop} {x : Nm} {c : Sc} {a : ℝ} {φ : ℝ → ℝ}, SI n v k c a → NI n v w S x φ →
      k + w = k' → NI n v k' S (x.sc c) fun t => a * φ t := fun hc hx e => e ▸ NI.sc h0 hv hc hx
  have cK' : NI n v 6 (Cl 4 0) _ (B7.cK n) := (NI.add hv (NI.add hv (scc K2 (lo W.c4 (by norm_num)) rfl)
    (scc F.K (lo W.c5 (by norm_num)) rfl)) (lo W.c6 (by norm_num))).congr fun t _ => by
      unfold B7.cK
      ring
  have n7' : NI n v 7 (Cl 5 0) (seven c.p f w d).n7 (B7.n7 n) :=
    NI.pr h0 hv hp (N0.mul h0 hv (fun i j m q => ⟨q.1, by have := q.2; omega⟩) W.ex cK') (ex_cont.mul C.cK)
      (fun t => rfl) fun y => rfl
  have cT' : FI n v (4 * n) 4 _ (cT n) :=
      (FI.add hv (FI.sm hv (-8) (FI.add hv (FI.mu hv F.a F.lagg (l'' := 4 * n) (by ring))
        (FI.mu hv F.lead F.b (by ring)))) (FI.sm hv 4 (FI.mu hv F.ab F.ab (by ring)))).congr
          fun t _ => by
        unfold cT
        push_cast
        ring
  have dd : EN n v 2 2 _ _ := EN.mul h0 hv W.del W.del
  have l5n : NI n v 5 (Cl 0 0) _ (B7.lg5 n) := (NI.add hv (NI.add hv (scc (SI.sm hv (-4) F.I) (lo dd (Nat.zero_le _)) rfl)
    (scc F.K (lo W.r4 (Nat.zero_le _)) rfl)) (lo W.r5 (Nat.zero_le _))).congr fun t _ => by
      rw [B7.lg5_split h0 h1]
      push_cast
      ring
  have l5' : FI n v (5 * n) 5 (seven c.p f w d).l5 (FHTNum.lg n) :=
    (FI.lg hv hp cT' (by push_cast; ring) (by linarith)
      (show SI n v 5 _ (FHTNum.lg n (5 / 4)) from SI.mu hv e1 (l5n.at1 hv))
      (fun t _ => (lg_der h0 h1 t).congr_deriv (by rw [B7.cThree_eq]))).pw (by ring)
  have m2n : NI n v 4 (Cl 0 0) _ (mTwo n) := (NI.add hv (NI.add hv
    (scc (SI.sm hv (-8) F.I) (lo W.del (Nat.zero_le _)) rfl) (scc (SI.sm hv (-2) K2) (lo dd (Nat.zero_le _)) rfl))
    (NI.add hv (scc (SI.sm hv 8 F.K) (lo W.l3 (Nat.zero_le _)) rfl) (lo W.M4 (Nat.zero_le _)))).congr fun t _ => by
      rw [B7.mTwo_split h0 h1]
      push_cast
      ring
  have hG : FI n v (3 * n + 1) 3 _ fun t => 4 * (av n t * (av n t * Bg n t)) + -8 * lead n t +
      -8 * (av n t * FHTNum.mid n t) :=
    (FI.add hv (FI.uu hv (FI.add hv (FI.sm hv 4 (FI.mu hv F.a F.ab (l'' := 3 * n) (by ring))) (FI.sm hv (-8) F.lead))
      (l' := 3 * n + 1) (by ring)) (FI.sm hv (-8) (FI.mu hv F.a F.mid (by ring)))).congr fun t _ => by
        push_cast
        ring
  have m2' : FI n v (4 * n + 2) 4 (seven c.p f w d).m2 (mTwo n) :=
    (FI.pr hv h0 hp hG (by push_cast; ring) (m2n.at1 hv) fun t _ => (mTwo_der h0 h1 t).congr_deriv (by
      unfold hTwo
      ring)).pw (by ring)
  have hc : FI n v (6 * n) 6 _ (cS n) := (FI.add hv (FI.add hv
    (FI.sm hv 16 (FI.mu hv F.lead (FI.add hv F.lagg (FI.sm hv (-1) (FI.mu hv F.ab F.b (by ring)))) (l'' := 6 * n)
      (by ring)))
    (FI.sm hv 8 (FI.mu hv F.ab (FI.add hv (FI.mu hv F.ab F.ab (l'' := 4 * n) (by ring))
      (FI.sm hv (-2) (FI.mu hv F.a F.lagg (by ring)))) (by ring))))
    (FI.sm hv (-2) (FI.add hv (FI.mu hv F.a l5' (by ring)) (FI.mu hv F.b F.tl (by ring))))).congr fun t _ => by
      unfold cS
      push_cast
      ring
  have t7' : FI n v (7 * n) 7 (seven c.p f w d).t7 (ts n) :=
    (FI.tl hv hp hc (by push_cast; ring) (fun t _ => (Tl_der (cF_po h0 h1) t).congr_deriv (by
      rw [cS_eq])) (ts_po h0 h1)).pw (by ring)
  have nu' : NI n v 7 (Cl 0 0) _ (B7.nu7 n) := (NI.add hv (NI.add hv
    (scc (SI.sm hv (-2) F.I3) (lo W.l2 (Nat.zero_le _)) rfl) (scc (SI.sm hv (-2) F.I) (lo W.n4 (Nat.zero_le _)) rfl))
    (n7'.low (Nat.zero_le _))).congr fun t _ => by
      rw [B7.nu7_split h0 h1]
      push_cast
      ring
  have I7' : SI n v 7 (seven c.p f w d).I7 (gSeven n) :=
    (SI.add hv (SI.mu hv e1 t7'.at1) (nu'.at1 hv)).congr (by
      rw [B7.ts_form]
      linear_combination (gSeven n - B7.nu7 n (5 / 4)) * ex_up (5 / 4))
  have unz : ∀ {s : Sc} {a : ℝ}, SI n v 0 s a → s.Is v a := fun h => Sc.Is.congr h (by rw [pow_zero, div_one])
  have x8' : (seven c.p f w d).x8.Is v (Real.cos (4 * (Real.pi * n))) :=
    ((unz F.c2).dbl hv).congr (by rw [show 2 * (2 * (Real.pi * n)) = 4 * (Real.pi * n) by ring])
  have x10' : (seven c.p f w d).x10.Is v (Real.cos (5 * (Real.pi * n))) :=
    (((x8'.mul hv (unz F.c1)).sm hv 2).add hv ((unz F.c3).sm hv (-1))).congr (by
      obtain ⟨k2, k3, k4, k5⟩ := B7.cos_all (Real.pi * n)
      rw [k3, k4, k5]
      push_cast
      ring)
  exact ⟨n7', l5', m2', t7', I7', F.c2, SI.of x8', SI.of x10', K2, K3⟩

end FHTZeros.TM
