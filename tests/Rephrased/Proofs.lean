import Rephrased.Article

/-! # Proofs of the definitions and claims of `article.tex`

* `definedI : wellDefinedI`: definition `I` makes sense (no division by zero, every
  argument in its domain). `definedness [h₁, …]` proves most of these; give it the
  facts it cannot find.
* `proofK : obligationK`: claim `K` holds. `intro_premises` introduces
  `cJ : claimJ` for each premise `J` (in a proof, the earlier steps and the cited
  results). A claim the text derives (a proof step, or a result with a compiled
  proof) may use only its premises, Mathlib and the article: `#leanify_certify`
  audits this.
* `companionK : obligationK` instead of `proofK` justifies a claim the text derives by a
  proof that is not the derivation of the text (from a formalization of the result, say):
  the claim is reported as justified by a companion proof, and it is not audited.
* `refuteK : meaningfulK ∧ ¬ claimK` instead records that claim `K` is false as
  stated; readers and the PDF margin then mark it.
* `satisfiedK : satisfiableK`: the hypotheses of claim `K` can hold together (give
  values for its variables: `leanify_values 1 2`). A claim whose hypotheses cannot all
  hold is true for an empty reason, and a step of a proof under them was not checked;
  the report says for which claims this is shown. It is asked once for each set of
  hypotheses, and not of the steps of a proof by contradiction.

`leanify_step` is the standard tactic for a whole obligation. The certificate reports
which claims that the text derives it closes.

A proof that still uses `sorry` leaves its claim unverified, and `lake build`
certifies the others. -/

namespace Rephrased.Proofs
open Rephrased Leanify

/-- Definition 0: `Q` (`Q_{\cdot,\cdot}`) is well defined. -/
theorem defined0 : wellDefined0 := by
  unfold wellDefined0
  definedness []

/-- Definition 1: `f` (`f_{\cdot}`) is well defined. -/
theorem defined1 : wellDefined1 := by
  unfold wellDefined1
  definedness []

/-- Definition 2: `h` is well defined. -/
theorem defined2 : wellDefined2 := by
  unfold wellDefined2
  definedness []

/-- Definition 3: `k` is well defined. -/
theorem defined3 : wellDefined3 := by
  unfold wellDefined3
  definedness []

/-- Definition 4: `w` is well defined. -/
theorem defined4 : wellDefined4 := by
  unfold wellDefined4
  definedness []

/-- Definition 5: `c` is well defined. -/
theorem defined5 : wellDefined5 := by
  unfold wellDefined5
  definedness []

/-- Definition 6: `T` is well defined. -/
theorem defined6 : wellDefined6 := by
  unfold wellDefined6
  definedness []

/-- Definition 7: `S` (`S_{\cdot}`) is well defined. -/
theorem defined7 : wellDefined7 := by
  unfold wellDefined7
  definedness []
  exact Prelude.isInt_one

/-- Definition 8: `b1` (`b_1`) is well defined. -/
theorem defined8 : wellDefined8 := by
  unfold wellDefined8
  definedness []

/-- Definition 9: `bDef` (`b_{\cdot}`) is well defined. -/
theorem defined9 : wellDefined9 := by
  unfold wellDefined9
  refine fun n hn => ⟨fun y m _ hm => ?_, ?_⟩
  · obtain ⟨hm, h2⟩ := hm
    by_cases h : m = 2
    · left; rw [h]; norm_num
    · right
      have h3 : (2 : ℝ) + 1 ≤ m :=
        Prelude.isInt.add_one_le_of_lt (Prelude.isInt_ofNat 2) hm (lt_of_le_of_ne h2 (Ne.symm h))
      exact ⟨hm.sub Prelude.isInt_one, by linarith⟩
  · classical
    -- two functions with these equations agree at `k + 1`, by induction
    have key : ∀ z : ℝ → ℝ, z 1 = b1 →
        (∀ x, Prelude.isInt x ∧ 2 ≤ x → z x = 2 * z (x - 1)) → ∀ k : ℕ, z (k + 1) = 2 ^ k * b1 := by
      intro z h1 hs k
      induction k with
      | zero => simpa using h1
      | succ k ih =>
        have h := hs ((k + 1 : ℕ) + 1) ⟨⟨(k + 1 : ℕ) + 1, by push_cast; ring⟩, by push_cast; linarith [k.cast_nonneg (α := ℝ)]⟩
        rw [h, add_sub_cancel_right]
        push_cast
        rw [ih]; ring
    have nat : ∀ x : ℝ, Prelude.isInt x ∧ 2 ≤ x → ∃ k : ℕ, x = k + 1 + 1 := by
      rintro x ⟨⟨m, rfl⟩, h2⟩
      have h2' : (2 : ℤ) ≤ m := by exact_mod_cast h2
      refine ⟨(m - 2).toNat, ?_⟩
      have h3 : (((m - 2).toNat : ℤ) : ℝ) = ((m - 2 : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
      push_cast at h3 ⊢
      linarith
    let y : ℝ → ℝ := fun x => if x = 1 ∨ Prelude.isInt x ∧ 2 ≤ x then 2 ^ (⌊x⌋₊ - 1) * b1 else 0
    have val : ∀ k : ℕ, y (k + 1) = 2 ^ k * b1 := by
      intro k
      have hk : ((k : ℝ) + 1 = 1) ∨ Prelude.isInt ((k : ℝ) + 1) ∧ 2 ≤ (k : ℝ) + 1 := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · left; simp
        · right
          have : (1 : ℝ) ≤ k := by exact_mod_cast h
          exact ⟨⟨k + 1, by push_cast; ring⟩, by linarith⟩
      have hf : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
        rw [Nat.floor_add_one k.cast_nonneg, Nat.floor_natCast]
      simp only [y, hk, ite_true, hf, Nat.add_sub_cancel]
    have hy : ∀ x : ℝ, (x = 1 → y x = b1) ∧ (Prelude.isInt x ∧ 2 ≤ x → y x = 2 * y (x - 1)) ∧
        (¬(x = 1 ∨ Prelude.isInt x ∧ 2 ≤ x) → y x = 0) := by
      refine fun x => ⟨?_, fun h => ?_, fun h => by simp only [y, h, ite_false]⟩
      · rintro rfl
        simpa using val 0
      · obtain ⟨k, rfl⟩ := nat x h
        have h1 := val (k + 1)
        push_cast at h1
        rw [h1, add_sub_cancel_right, val k]; ring
    refine ⟨y, hy, fun z hz => funext fun x => ?_⟩
    by_cases hx : x = 1 ∨ Prelude.isInt x ∧ 2 ≤ x
    · have hzk := key z ((hz 1).1 rfl) fun x => (hz x).2.1
      rcases hx with rfl | hx
      · rw [(hz 1).1 rfl, (hy 1).1 rfl]
      · obtain ⟨k, rfl⟩ := nat x hx
        have h1 := hzk (k + 1)
        have h2 := val (k + 1)
        push_cast at h1 h2
        rw [h1, h2]
    · rw [(hz x).2.2 hx, (hy x).2.2 hx]

/-- Definition 10: `A` is well defined. -/
theorem defined10 : wellDefined10 := by
  unfold wellDefined10
  definedness []

/-- Definition 11: `g` is well defined. -/
theorem defined11 : wellDefined11 := by
  unfold wellDefined11
  definedness []

/-- Claim 0, statement (theorem at line 34; no premises):
`\forall x\in \mathbb{R}\text{ with }0<x\land x<1,\ \forall y\in \mathbb{R}\text{ with }y\in \mathbb{Z}\land 1\le y,\ Q_{y,x}(1)=x+1` -/
theorem proof0 : obligation0 := by
  intro_premises
  refine ⟨by unfold meaningful0; definedness [], fun g hg n hn => ?_⟩
  simp only [Q, Prelude.zpow, one_zpow]
  ring

/-- The hypotheses of claim 0 can hold together:
`\exists x\in \mathbb{R},\ (0<x\land x<1)\land (\exists y\in \mathbb{R},\ y\in \mathbb{Z}\land 1\le y)` -/
theorem satisfied0 : satisfiable0 := by
  unfold satisfiable0
  leanify_values (1/2) 1

/-- Claim 1, statement (lemma at line 38; no premises):
`\forall x\in \mathbb{R}\text{ with }0<x,\ f_{x}(1)=x` -/
theorem proof1 : obligation1 := by
  leanify_step

/-- The hypotheses of claim 1 can hold together:
`\exists x\in \mathbb{R},\ 0<x` -/
theorem satisfied1 : satisfiable1 := by
  unfold satisfiable1
  leanify_values 1

/-- Claim 2, statement (lemma at line 42; no premises):
`h(0)=1` -/
theorem proof2 : obligation2 := by
  leanify_step

/-- Claim 3, statement (lemma at line 42; no premises):
`k(1)=1` -/
theorem proof3 : obligation3 := by
  leanify_step

/-- Claim 4, statement (lemma at line 42; no premises):
`w(1)=2` -/
theorem proof4 : obligation4 := by
  leanify_step

/-- Claim 5, statement (lemma at line 42; no premises):
`T(2)=8` -/
theorem proof5 : obligation5 := by
  leanify_step

/-- Claim 6, statement (lemma at line 42; no premises):
`2<c` -/
theorem proof6 : obligation6 := by
  intro_premises
  refine ⟨by unfold meaningful6; definedness [], ?_⟩
  show 2 < c
  have h : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  simp only [c, ← Real.sqrt_eq_rpow]
  linarith

/-- Claim 7, statement (lemma at line 54; no premises):
`S_{2}=3` -/
theorem proof7 : obligation7 := by
  intro_premises
  refine ⟨⟨Prelude.isInt_ofNat 2, by norm_num⟩, ?_⟩
  unfold claim7 S Prelude.finSum
  have h : Finset.Icc (⌈(1 : ℝ)⌉) (⌊(2 : ℝ)⌋) = {1, 2} := by
    rw [Int.ceil_one, show ⌊(2 : ℝ)⌋ = 2 by norm_num]; decide
  rw [h]
  norm_num

/-- Claim 8, statement (lemma at line 54; no premises):
`b_{2}=2` -/
theorem proof8 : obligation8 := by
  intro_premises
  refine ⟨Or.inr ⟨Prelude.isInt_ofNat 2, le_refl _⟩, ?_⟩
  obtain ⟨y, hy, _⟩ := (defined9 1 (Or.inl rfl)).2
  have h := Classical.epsilon_spec (p := fun x : ℝ → ℝ => ∀ x_1 : ℝ, (x_1 = 1 → x x_1 = b1) ∧
    (Prelude.isInt x_1 ∧ 2 ≤ x_1 → x x_1 = 2 * x (x_1 - 1)) ∧
      (¬(x_1 = 1 ∨ Prelude.isInt x_1 ∧ 2 ≤ x_1) → x x_1 = 0)) ⟨y, hy⟩
  show bDef 2 = 2
  have h2 : bDef 2 = 2 * bDef (2 - 1) := (h 2).2.1 ⟨Prelude.isInt_ofNat 2, le_refl _⟩
  have h1 : bDef 1 = b1 := (h 1).1 rfl
  rw [h2, show (2 : ℝ) - 1 = 1 by norm_num, h1, b1]
  norm_num

/-- Claim 9, statement (lemma at line 54; no premises):
`A(2)` -/
theorem proof9 : obligation9 := by
  leanify_step

/-- Claim 10, statement (theorem at line 58; no premises):
`\forall x\in \mathbb{Z},\ (\exists z\in \mathbb{R},\ z\in \mathbb{Z}\land x=2\,z)\Rightarrow (\exists z\in \mathbb{R},\ z\in \mathbb{Z}\land {x}^{2}=2\,z)` -/
theorem proof10 : obligation10 := by
  intro_premises
  refine ⟨by unfold meaningful10; definedness [], ?_⟩
  rintro x hx ⟨z, hz, rfl⟩
  exact ⟨2 * z ^ 2, (Prelude.isInt_ofNat 2).mul (hz.pow 2), by ring⟩

/-- The hypotheses of claim 10 can hold together:
`\exists x\in \mathbb{R},\ x\in \mathbb{Z}\land (\exists z\in \mathbb{R},\ z\in \mathbb{Z}\land x=2\,z)` -/
theorem satisfied10 : satisfiable10 := by
  exact ⟨2, Prelude.isInt_ofNat 2, 1, Prelude.isInt_one, by norm_num⟩

/-- Claim 11, statement (theorem at line 58; no premises):
`\forall x\in \mathbb{Z},\ (\exists z\in \mathbb{R},\ z\in \mathbb{Z}\land x=2\,z+1)\Rightarrow (\exists z\in \mathbb{R},\ z\in \mathbb{Z}\land {x}^{2}=2\,z+1)` -/
theorem proof11 : obligation11 := by
  intro_premises
  refine ⟨by unfold meaningful11; definedness [], ?_⟩
  rintro x hx ⟨z, hz, rfl⟩
  exact ⟨2 * z ^ 2 + 2 * z, ((Prelude.isInt_ofNat 2).mul (hz.pow 2)).add ((Prelude.isInt_ofNat 2).mul hz), by ring⟩

/-- The hypotheses of claim 11 can hold together:
`\exists x\in \mathbb{R},\ x\in \mathbb{Z}\land (\exists z\in \mathbb{R},\ z\in \mathbb{Z}\land x=2\,z+1)` -/
theorem satisfied11 : satisfiable11 := by
  exact ⟨1, Prelude.isInt_one, 0, Prelude.isInt_zero, by norm_num⟩

/-- Claim 12, statement (theorem at line 62; no premises):
`\forall x\in \mathbb{Z},\ (\exists z\in \mathbb{R},\ z\in \mathbb{Z}\land x=2\,z)\Leftrightarrow (\exists z\in \mathbb{R},\ z\in \mathbb{Z}\land x+2=2\,z)` -/
theorem proof12 : obligation12 := by
  intro_premises
  refine ⟨by unfold meaningful12; definedness [], fun x hx => ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨z + 1, hz.add Prelude.isInt_one, by linarith⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨z - 1, hz.sub Prelude.isInt_one, by linarith⟩

/-- The hypotheses of claim 12 can hold together:
`\exists x\in \mathbb{R},\ x\in \mathbb{Z}` -/
theorem satisfied12 : satisfiable12 := by
  unfold satisfiable12
  leanify_values 0

/-- Claim 13, statement (theorem at line 68; no premises):
`\forall x\in \mathbb{R}\text{ with }0<x,\ \exists y\in \mathbb{R},\ (0<y\land {y}^{2}=x)\land (\forall z\in \mathbb{R}\text{ with }0<z\land {z}^{2}=x,\ z=y)` -/
theorem proof13 : obligation13 := by
  intro_premises
  refine ⟨by unfold meaningful13; definedness [], fun x hx => ?_⟩
  refine ⟨Real.sqrt x, ⟨Real.sqrt_pos.mpr hx, Real.sq_sqrt hx.le⟩, fun z hz => ?_⟩
  rw [← hz.2, Real.sqrt_sq hz.1.le]

/-- Claim 14, statement (lemma at line 72; no premises):
`\neg (\exists x\in \mathbb{R},\ {x}^{2}=-1)` -/
theorem proof14 : obligation14 := by
  intro_premises
  refine ⟨by unfold meaningful14; definedness [], ?_⟩
  rintro ⟨x, hx⟩
  nlinarith [sq_nonneg x]

/-- Claim 15, statement (lemma at line 76; no premises):
`\exists x\in \mathbb{R},\ {x}^{3}-x=0` -/
theorem proof15 : obligation15 := by
  intro_premises
  exact ⟨by unfold meaningful15; definedness [], 0, by norm_num⟩

/-- Claim 16, statement (lemma at line 80; no premises):
`\operatorname{convex}(g)\text{ on }\{x:\top\}` -/
theorem proof16 : obligation16 := by
  intro_premises
  refine ⟨by unfold meaningful16; definedness [], ?_⟩
  show ConvexOn ℝ {x : ℝ | True} fun x : ℝ => x ^ 2
  exact (Even.convexOn_pow (n := 2) even_two)

/-- Claim 17, statement (lemma at line 84; no premises):
`\lim_{x\to\infty,\ x\in \mathbb{N}}\frac{1}{x}=0` -/
theorem proof17 : obligation17 := by
  intro_premises
  -- the limit within the positive integers exists, and is `0`
  have ne : (Filter.atTop ⊓ Filter.principal {x : ℝ | Prelude.isNat x ∧ ¬x = 0}).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro U hU
    obtain ⟨a, ha⟩ := Filter.mem_atTop_sets.mp hU
    refine ⟨((⌈a⌉₊ + 1 : ℕ) : ℝ), ha _ ?_, ⟨_, rfl⟩, by positivity⟩
    push_cast
    linarith [Nat.le_ceil a]
  have lim : Filter.Tendsto (fun x : ℝ => 1 / x)
      (Filter.atTop ⊓ Filter.principal {x : ℝ | Prelude.isNat x ∧ ¬x = 0}) (nhds 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.mono_left inf_le_left
  have := ne
  exact ⟨⟨ne, 0, lim⟩, lim.limUnder_eq⟩

/-- Claim 18, statement (theorem at line 88; no premises):
`\forall x\in \mathbb{R},\ (\exists y\in \mathbb{R},\ {y}^{2}=x)\Leftrightarrow 0\le x` -/
theorem proof18 : obligation18 := by
  intro_premises
  refine ⟨by unfold meaningful18; definedness [], fun x => ⟨?_, fun h => ⟨Real.sqrt x, Real.sq_sqrt h⟩⟩⟩
  rintro ⟨y, rfl⟩
  positivity

/-- Claim 19, statement (theorem at line 89; no premises):
`\forall x\in \mathbb{R}\text{ with }x<0,\ \neg (\exists y\in \mathbb{R},\ {y}^{2}=x)` -/
theorem proof19 : obligation19 := by
  intro_premises
  refine ⟨by unfold meaningful19; definedness [], ?_⟩
  rintro x hx ⟨y, rfl⟩
  nlinarith [sq_nonneg y]

/-- The hypotheses of claim 19 can hold together:
`\exists x\in \mathbb{R},\ x<0` -/
theorem satisfied19 : satisfiable19 := by
  unfold satisfiable19
  leanify_values (-1)

/-- Claim 20, statement (theorem at line 97; no premises):
`\forall x\in \mathbb{R},\ (\exists y\in \mathbb{R},\ {y}^{2}=x)\Leftrightarrow 0\le x` -/
theorem proof20 : obligation20 := by
  intro_premises
  refine ⟨by unfold meaningful20; definedness [], fun x => ⟨?_, fun h => ⟨Real.sqrt x, Real.sq_sqrt h⟩⟩⟩
  rintro ⟨y, rfl⟩
  positivity

/-- Claim 21, statement (theorem at line 102; no premises):
`\forall x\in \mathbb{Z},\ (\exists z\in \mathbb{R},\ z\in \mathbb{Z}\land x=2\,z)\Leftrightarrow (\exists y\in \mathbb{R},\ y\in \mathbb{Z}\land x=2\,y)` -/
theorem proof21 : obligation21 := by
  leanify_step

/-- Claim 22, statement (theorem at line 107; no premises):
`\forall x\in \mathbb{R},\ {x}^{2}=1\Leftrightarrow x=-1\lor x=1` -/
theorem proof22 : obligation22 := by
  leanify_step

/-- Claim 23, statement (theorem at line 115; no premises):
`\forall x\in \mathbb{R},\ x=0\Leftrightarrow {x}^{2}=0` -/
theorem proof23 : obligation23 := by
  leanify_step

/-- Claim 24, statement (theorem at line 115; no premises):
`\forall x\in \mathbb{R},\ {x}^{2}=0\Leftrightarrow (\forall y\in \mathbb{R}\text{ with }0<y,\ x\,y=0)` -/
theorem proof24 : obligation24 := by
  intro_premises
  refine ⟨by unfold meaningful24; definedness [], fun x => ⟨fun h y _ => ?_, fun h => ?_⟩⟩
  · simp [pow_eq_zero_iff (two_ne_zero) |>.mp h]
  · have := h 1 one_pos
    simp_all

/-- Claim 25, statement (theorem at line 124; no premises):
`\forall x\in \mathbb{R},\ 0\le {x}^{2}` -/
theorem proof25 : obligation25 := by
  leanify_step

/-- Claim 26, statement (theorem at line 124; no premises):
`\forall x\in \mathbb{R},\ {x}^{2}=0\Leftrightarrow x=0` -/
theorem proof26 : obligation26 := by
  leanify_step

/-- Claim 27, statement (theorem at line 132; no premises):
`\forall x\in \mathbb{R}\text{ with }1<x,\ x<{x}^{2}` -/
theorem proof27 : obligation27 := by
  leanify_step

/-- The hypotheses of claim 27 can hold together:
`\exists x\in \mathbb{R},\ 1<x` -/
theorem satisfied27 : satisfiable27 := by
  unfold satisfiable27
  leanify_values 2

/-- Claim 28, statement (theorem at line 132; no premises):
`\forall x\in \mathbb{R}\text{ with }x<0,\ x<{x}^{2}` -/
theorem proof28 : obligation28 := by
  leanify_step

/-- Claim 29, statement (theorem at line 136; no premises):
`\forall x\in \mathbb{R},\ \forall y\in \mathbb{R},\ 2\,x\,y\le {x}^{2}+{y}^{2}` -/
theorem proof29 : obligation29 := by
  intro_premises
  refine ⟨by unfold meaningful29; definedness [], fun x y => ?_⟩
  nlinarith [sq_nonneg (x - y)]

/-- Claim 30, statement (theorem at line 136; no premises):
`\forall x\in \mathbb{R},\ \forall y\in \mathbb{R},\ {x}^{2}+{y}^{2}=2\,x\,y\Leftrightarrow x=y` -/
theorem proof30 : obligation30 := by
  leanify_step

/-- Claim 31, statement (theorem at line 140; no premises):
`\forall x\in \mathbb{R},\ 0\le {x}^{2}` -/
theorem proof31 : obligation31 := by
  leanify_step

/-- Claim 32, statement (theorem at line 140; no premises):
`\forall x\in \mathbb{R}\text{ with }\neg (x=0),\ 0<{x}^{2}` -/
theorem proof32 : obligation32 := by
  leanify_step

/-- The hypotheses of claim 32 can hold together:
`\exists x\in \mathbb{R},\ \neg (x=0)` -/
theorem satisfied32 : satisfiable32 := by
  unfold satisfiable32
  leanify_values 1

/-- Claim 33, statement (lemma at line 144; no premises):
`\forall x\in \mathbb{R},\ \forall y\in \mathbb{R}\text{ with }x<y,\ \exists z\in \mathbb{R},\ x<z\land z<y` -/
theorem proof33 : obligation33 := by
  intro_premises
  refine ⟨by unfold meaningful33; definedness [], fun x y h => ?_⟩
  exact ⟨(x + y) / 2, by linarith, by linarith⟩

/-- The hypotheses of claim 33 can hold together:
`\exists x\in \mathbb{R},\ \exists y\in \mathbb{R},\ x<y` -/
theorem satisfied33 : satisfiable33 := by
  unfold satisfiable33
  leanify_values 0 1

/-- Claim 34, statement (lemma at line 149; no premises):
`\forall x\in \mathbb{R},\ \forall y\in \mathbb{R},\ 2\,x\,y\le {x}^{2}+{y}^{2}` -/
theorem proof34 : obligation34 := by
  intro_premises
  refine ⟨by unfold meaningful34; definedness [], fun x y => ?_⟩
  nlinarith [sq_nonneg (x - y)]

/-- Claim 35, statement (lemma at line 153; no premises):
`\forall x\in \mathbb{R}\to \mathbb{R}\text{ with }x(0)=1,\ {x(0)}^{2}=1` -/
theorem proof35 : obligation35 := by
  leanify_step

/-- The hypotheses of claim 35 can hold together:
`\exists x\in \mathbb{R}\to \mathbb{R},\ x(0)=1` -/
theorem satisfied35 : satisfiable35 := by
  unfold satisfiable35
  leanify_values 1

/-- Claim 36, statement (theorem at line 169; no premises):
`\forall x\in \mathbb{R}\text{ with }0<x,\ 0<{x}^{2}` -/
theorem proof36 : obligation36 := by
  leanify_step

/-- The hypotheses of claim 36 can hold together:
`\exists x\in \mathbb{R},\ 0<x` -/
theorem satisfied36 : satisfiable36 := by
  unfold satisfiable36
  leanify_values 1

/-- Claim 37, statement (theorem at line 173; no premises):
`\forall x\in \mathbb{R}\text{ with }0<x,\ x<1\Rightarrow {x}^{2}<x` -/
theorem proof37 : obligation37 := by
  leanify_step

/-- The hypotheses of claim 37 can hold together:
`\exists x\in \mathbb{R},\ 0<x\land x<1` -/
theorem satisfied37 : satisfiable37 := by
  unfold satisfiable37
  leanify_values (1/2)

end Rephrased.Proofs
