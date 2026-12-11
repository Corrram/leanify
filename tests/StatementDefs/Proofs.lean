import StatementDefs.Article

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

namespace StatementDefs.Proofs
open StatementDefs

/-- Definition 0: `m` is well defined. -/
theorem defined0 : wellDefined0 := by
  unfold wellDefined0
  definedness []

/-- Definition 1: `g` is well defined. -/
theorem defined1 : wellDefined1 := by
  unfold wellDefined1
  definedness []

/-- Definition 2: `m2` (`m`) is well defined. -/
theorem defined2 : wellDefined2 := by
  unfold wellDefined2
  definedness []

/-- Definition 3: `h` is well defined. -/
theorem defined3 : wellDefined3 := by
  unfold wellDefined3
  definedness []

/-- Definition 4: `y` is well defined. -/
theorem defined4 : wellDefined4 := by
  unfold wellDefined4
  definedness []

/-- Definition 5: `o` is well defined. -/
theorem defined5 : wellDefined5 := by
  unfold wellDefined5
  definedness []

/-- Definition 6: `I` is well defined. -/
theorem defined6 : wellDefined6 := by
  unfold wellDefined6
  definedness []

/-- Definition 7: `q` is well defined. -/
theorem defined7 : wellDefined7 := by
  unfold wellDefined7
  definedness []

/-- Definition 8: `y8` (`y`) is well defined. -/
theorem defined8 : wellDefined8 := by
  unfold wellDefined8
  definedness []

/-- Definition 9: `y9` (`y`) is well defined. -/
theorem defined9 : wellDefined9 := by
  unfold wellDefined9
  definedness []

/-- Claim 0, statement (theorem at line 17; no premises):
`\forall x\in \mathbb{R},\ 0<x\Rightarrow (\forall y\in \mathbb{R},\ 0<y\Rightarrow g(x,y)\le m(x,y))` -/
theorem proof0 : obligation0 := by
  intro_premises
  refine ⟨by unfold meaningful0; definedness [], fun a ha b hb => ?_⟩
  simp only [g, m]
  rw [← Real.sqrt_eq_rpow]
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (a - b)]

/-- The hypotheses of claim 0 can hold together:
`\exists x\in \mathbb{R},\ 0<x\land (\exists y\in \mathbb{R},\ 0<y)` -/
theorem satisfied0 : satisfiable0 := by
  unfold satisfiable0
  leanify_values 1 1

/-- Claim 1, statement (lemma at line 23; no premises):
`\forall x\in \mathbb{R},\ 0<x\Rightarrow (\forall y\in \mathbb{R},\ 0<y\Rightarrow 0<m(x,y))` -/
theorem proof1 : obligation1 := by
  leanify_step

/-- Claim 2, statement (proposition at line 29; no premises):
`\forall x\in \mathbb{R},\ 0<x\Rightarrow (\forall y\in \mathbb{R},\ 0<y\Rightarrow h(x,y)\le \frac{x+y}{2})` -/
theorem proof2 : obligation2 := by
  intro_premises
  refine ⟨by unfold meaningful2; definedness [], fun a ha b hb => ?_⟩
  simp only [h]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (a - b)]

/-- Claim 3, statement (lemma at line 35; no premises):
`\forall x\in \mathbb{R},\ 0<x\Rightarrow 2\le y(x)` -/
theorem proof3 : obligation3 := by
  intro_premises
  refine ⟨by unfold meaningful3; definedness [], fun x hx => ?_⟩
  simp only [y]
  rw [← sub_nonneg]
  have : x + 1 / x - 2 = (x - 1) ^ 2 / x := by field_simp; ring
  rw [this]
  positivity

/-- The hypotheses of claim 3 can hold together:
`\exists x\in \mathbb{R},\ 0<x` -/
theorem satisfied3 : satisfiable3 := by
  unfold satisfiable3
  leanify_values 1

/-- Claim 4, statement (lemma at line 41; no premises):
`\forall x\in \mathbb{R},\ \forall y\in \mathbb{R},\ y=\lvert x\rvert\Rightarrow x\le y` -/
theorem proof4 : obligation4 := by
  leanify_step

/-- The hypotheses of claim 4 can hold together:
`\exists x\in \mathbb{R},\ \exists y\in \mathbb{R},\ y=\lvert x\rvert` -/
theorem satisfied4 : satisfiable4 := by
  unfold satisfiable4
  leanify_values 1 1

/-- Claim 5, statement (lemma at line 41; no premises):
`\forall x\in \mathbb{R},\ \forall y\in \mathbb{R},\ y=\lvert x\rvert\Rightarrow -x\le y` -/
theorem proof5 : obligation5 := by
  leanify_step

/-- Claim 6, statement (lemma at line 45; no premises):
`\forall x\in \mathbb{R},\ 0<x\land x<1\Rightarrow 0<o(x)` -/
theorem proof6 : obligation6 := by
  leanify_step

/-- The hypotheses of claim 6 can hold together:
`\exists x\in \mathbb{R},\ 0<x\land x<1` -/
theorem satisfied6 : satisfiable6 := by
  unfold satisfiable6
  leanify_values (1/2)

/-- Claim 7, statement (lemma at line 49; no premises):
`\forall x\in \mathbb{R},\ \forall y\in \mathbb{R},\ x<y\Rightarrow I(x,y,\frac{x+y}{2})` -/
theorem proof7 : obligation7 := by
  leanify_step

/-- The hypotheses of claim 7 can hold together:
`\exists x\in \mathbb{R},\ \exists y\in \mathbb{R},\ x<y` -/
theorem satisfied7 : satisfiable7 := by
  unfold satisfiable7
  leanify_values 0 1

/-- Claim 8, statement (proposition at line 53; no premises):
`\forall x\in [0,1],\ x\,q(x)\le \frac{1}{4}` -/
theorem proof8 : obligation8 := by
  intro_premises
  refine ⟨by unfold meaningful8; definedness [], fun p hp => ?_⟩
  simp only [q]
  nlinarith [sq_nonneg (p - 1 / 2)]

/-- The hypotheses of claim 8 can hold together:
`\exists x\in \mathbb{R},\ 0\le x\land x\le 1` -/
theorem satisfied8 : satisfiable8 := by
  unfold satisfiable8
  leanify_values 0

/-- Claim 9, statement (lemma at line 59; no premises):
`\forall x\in \mathbb{R},\ 0\le {x}^{2}` -/
theorem proof9 : obligation9 := by
  leanify_step

/-- Claim 10, statement (theorem at line 67; no premises):
`\forall x\in \mathbb{R},\ \exists y\in \mathbb{R},\ y\in \mathbb{Z}\land x<y` -/
theorem proof10 : obligation10 := by
  intro_premises
  refine ⟨by unfold meaningful10; definedness [], fun x => ?_⟩
  refine ⟨(⌊x⌋ + 1 : ℤ), ⟨⌊x⌋ + 1, rfl⟩, ?_⟩
  push_cast
  exact Int.lt_floor_add_one x

/-- Claim 11, statement (proposition at line 71; no premises):
`\forall x\in \mathbb{R},\ 0<x\Rightarrow 2\le y(x)` -/
theorem proof11 : obligation11 := by
  intro_premises
  refine ⟨by unfold meaningful11; definedness [], fun x hx => ?_⟩
  simp only [y8]
  rw [← sub_nonneg]
  have : x + 1 / x - 2 = (x - 1) ^ 2 / x := by field_simp; ring
  rw [this]
  positivity

/-- Claim 12, statement (lemma at line 75; no premises):
`\forall x\in \mathbb{R},\ 0<x\Rightarrow 1<y(x)` -/
theorem proof12 : obligation12 := by
  leanify_step

/-- Definition 10: `m` is well defined. -/
theorem defined10 : wellDefined10 := by
  unfold wellDefined10
  definedness []

/-- Definition 11: `\ell` is well defined. -/
theorem defined11 : wellDefined11 := by
  unfold wellDefined11
  definedness []

/-- Definition 12: `s` is well defined. -/
theorem defined12 : wellDefined12 := by
  unfold wellDefined12
  definedness []

/-- Definition 13: `t` is well defined. -/
theorem defined13 : wellDefined13 := by
  unfold wellDefined13
  definedness []

/-- Claim 13 (lemma at line 85):
`\forall x\in \mathbb{R},\ 0<x\Rightarrow (\forall y\in \mathbb{R},\ 0<y\Rightarrow 0<m(x,y))` -/
theorem proof13 : obligation13 := by
  leanify_step

/-- Claim 14 (lemma at line 89):
`\forall x\in \mathbb{R},\ 1<x\Rightarrow 0<\ell(x)` -/
theorem proof14 : obligation14 := by
  intro_premises
  refine ⟨by unfold meaningful14; definedness [], fun x hx => ?_⟩
  simp only [ell]
  exact Real.log_pos hx

/-- Claim 15 (theorem at line 93):
`\forall x\in \mathbb{R},\ 0<s(x)` -/
theorem proof15 : obligation15 := by
  leanify_step

/-- Claim 16 (proof of theorem shift-claim at line 96):
`\forall x\in \mathbb{R},\ 0\le t(x)` -/
theorem proof16 : obligation16 := by
  leanify_step

/-- Claim 17 (proof of theorem shift-claim at line 96):
`\forall x\in \mathbb{R},\ 0<s(x)` -/
theorem proof17 : obligation17 := by
  leanify_step

/-- The hypotheses of claim 14 can hold together:
`\exists x\in \mathbb{R},\ 1<x` -/
theorem satisfied14 : satisfiable14 := by
  unfold satisfiable14
  leanify_values 2

end StatementDefs.Proofs
