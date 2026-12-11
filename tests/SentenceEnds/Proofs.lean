import SentenceEnds.Article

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

namespace SentenceEnds.Proofs
open SentenceEnds

/-- Definition 0: `y` is well defined. -/
theorem defined0 : wellDefined0 := by
  unfold wellDefined0
  definedness []

/-- Definition 1: `c` is well defined. -/
theorem defined1 : wellDefined1 := by
  unfold wellDefined1
  definedness []

/-- Definition 2: `m` is well defined. -/
theorem defined2 : wellDefined2 := by
  unfold wellDefined2
  definedness []

/-- Definition 3: `u` is well defined. -/
theorem defined3 : wellDefined3 := by
  unfold wellDefined3
  definedness []

/-- Definition 4: `v` is well defined. -/
theorem defined4 : wellDefined4 := by
  unfold wellDefined4
  definedness []

/-- Claim 0, statement (lemma at line 16; no premises):
`\forall x\in \mathbb{R},\ 0\le y(x)` -/
theorem proof0 : obligation0 := by
  leanify_step

/-- Claim 1, statement (lemma at line 20; no premises):
`\forall x\in \mathbb{R},\ \forall y\in \mathbb{R},\ 2\,c(x,y)\le {x}^{2}+{y}^{2}` -/
theorem proof1 : obligation1 := by
  intro_premises
  refine ⟨by unfold meaningful1; definedness [], ?_⟩
  intro x y
  simp only [c]
  nlinarith [sq_nonneg (x - y)]

/-- Claim 2, statement (lemma at line 24; no premises):
`\forall x\in \mathbb{R},\ x\in \mathbb{Z}\Rightarrow (\exists z\in \mathbb{R},\ z\in \mathbb{Z}\land m(x)=2\,z)` -/
theorem proof2 : obligation2 := by
  intro_premises
  refine ⟨by unfold meaningful2; definedness [], ?_⟩
  rintro _ ⟨n, rfl⟩
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
  have h : ((n * (n + 1) : ℤ) : ℝ) = ((k + k : ℤ) : ℝ) := by rw [hk]
  push_cast at h
  exact ⟨(k : ℝ), ⟨k, rfl⟩, by simp only [m]; linear_combination h⟩

/-- The hypotheses of claim 2 can hold together:
`\exists x\in \mathbb{R},\ x\in \mathbb{Z}` -/
theorem satisfied2 : satisfiable2 := by
  leanify_values 0

/-- Claim 3, statement (lemma at line 28; no premises):
`\forall x\in \mathbb{R},\ 0<u(x)+v` -/
theorem proof3 : obligation3 := by
  leanify_step

/-- Claim 4, statement (lemma at line 36; no premises):
`\forall x\in \mathbb{R}\to \mathbb{R},\ \operatorname{continuous}(x)\text{ on }\{z:\top\}\Rightarrow (\forall y\in \mathbb{R},\ 0\le {x(y)}^{2})` -/
theorem proof4 : obligation4 := by
  leanify_step

/-- The hypotheses of claim 4 can hold together:
`\exists x\in \mathbb{R}\to \mathbb{R},\ \operatorname{continuous}(x)\text{ on }\{z:\top\}` -/
theorem satisfied4 : satisfiable4 := by
  unfold satisfiable4
  exact ⟨fun x => x, continuousOn_id⟩

/-- Claim 5, statement (lemma at line 40; no premises):
`\forall x\in \mathbb{R},\ x\in \mathbb{Z}\land 2\le x\land (\forall z\in \mathbb{R},\ \forall s\in \mathbb{R},\ (z\in \mathbb{N}\land s\in \mathbb{N})\land z\,s=x\Rightarrow z=1\lor s=1)\Rightarrow 2\le x` -/
theorem proof5 : obligation5 := by
  leanify_step

/-- The hypotheses of claim 5 can hold together:
`\exists x\in \mathbb{R},\ x\in \mathbb{Z}\land 2\le x\land (\forall z\in \mathbb{R},\ \forall s\in \mathbb{R},\ (z\in \mathbb{N}\land s\in \mathbb{N})\land z\,s=x\Rightarrow z=1\lor s=1)` -/
theorem satisfied5 : satisfiable5 := by
  unfold satisfiable5
  refine ⟨2, ⟨2, by norm_num⟩, le_rfl, ?_⟩
  rintro _ _ ⟨⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, h⟩
  have h' : a * b = 2 := by exact_mod_cast h
  rcases Nat.prime_two.eq_one_or_self_of_dvd a ⟨b, h'.symm⟩ with ha | ha
  · left; simp [ha]
  · right; subst ha; have hb : b = 1 := by omega
    simp [hb]

/-- Claim 6, statement (lemma at line 44; no premises):
`\forall x\in \mathbb{R},\ x\in \mathbb{Z}\Rightarrow (\forall y\in \mathbb{R},\ y\in \mathbb{Z}\Rightarrow 2\,x\,y\le {x}^{2}+{y}^{2})` -/
theorem proof6 : obligation6 := by
  intro_premises
  refine ⟨by unfold meaningful6; definedness [], ?_⟩
  intro x _ y _
  nlinarith [sq_nonneg (x - y)]

/-- The hypotheses of claim 6 can hold together:
`\exists x\in \mathbb{R},\ x\in \mathbb{Z}\land (\exists y\in \mathbb{R},\ y\in \mathbb{Z})` -/
theorem satisfied6 : satisfiable6 := by
  leanify_values 0 0

/-- Claim 7, statement (lemma at line 50; no premises):
`\forall x\in \mathbb{R},\ 0\le {x}^{2}` -/
theorem proof7 : obligation7 := by
  leanify_step

/-- Claim 8, statement (lemma at line 50; no premises):
`\forall x\in \mathbb{R},\ 0<{x}^{2}+1` -/
theorem proof8 : obligation8 := by
  leanify_step

/-- Claim 9, statement (lemma at line 54; no premises):
`\forall x\in \mathbb{R},\ 0<x\Rightarrow 0<{x}^{2}` -/
theorem proof9 : obligation9 := by
  leanify_step

/-- The hypotheses of claim 9 can hold together:
`\exists x\in \mathbb{R},\ 0<x` -/
theorem satisfied9 : satisfiable9 := by
  leanify_values 1

/-- Claim 10, statement (lemma at line 54; no premises):
`\forall x\in \mathbb{R},\ 0<x\Rightarrow 0<{x}^{3}` -/
theorem proof10 : obligation10 := by
  leanify_step

/-- Claim 11, statement (lemma at line 58; no premises):
`\forall x\in \mathbb{R},\ x\in \mathbb{Z}\Rightarrow 2\in \mathbb{Z}\land {x}^{2}-x\in \mathbb{Z}\land (\exists y\in \mathbb{R},\ y\in \mathbb{Z}\land {x}^{2}-x=2\,y)` -/
theorem proof11 : obligation11 := by
  intro_premises
  refine ⟨by unfold meaningful11; definedness [], ?_⟩
  rintro _ ⟨n, rfl⟩
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self (n - 1)
  have h : (((n - 1) * (n - 1 + 1) : ℤ) : ℝ) = ((k + k : ℤ) : ℝ) := by rw [hk]
  push_cast at h
  exact ⟨⟨2, by norm_num⟩, ⟨n ^ 2 - n, by simp⟩,
    (k : ℝ), ⟨k, rfl⟩, by linear_combination h⟩

/-- Claim 12, statement (lemma at line 58; no premises):
`\forall x\in \mathbb{R},\ x\in \mathbb{Z}\Rightarrow 2\in \mathbb{Z}\land {x}^{2}-x+2\in \mathbb{Z}\land (\exists y\in \mathbb{R},\ y\in \mathbb{Z}\land {x}^{2}-x+2=2\,y)` -/
theorem proof12 : obligation12 := by
  intro_premises
  refine ⟨by unfold meaningful12; definedness [], ?_⟩
  rintro _ ⟨n, rfl⟩
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self (n - 1)
  have h : (((n - 1) * (n - 1 + 1) : ℤ) : ℝ) = ((k + k : ℤ) : ℝ) := by rw [hk]
  push_cast at h
  exact ⟨⟨2, by norm_num⟩, ⟨n ^ 2 - n + 2, by simp⟩,
    (k : ℝ) + 1, ⟨k + 1, by simp⟩, by linear_combination h⟩

/-- Claim 13, statement (lemma at line 62; no premises):
`\forall x\in \mathbb{R},\ 1\le x\Rightarrow x\le {x}^{2}` -/
theorem proof13 : obligation13 := by
  leanify_step

/-- The hypotheses of claim 13 can hold together:
`\exists x\in \mathbb{R},\ 1\le x` -/
theorem satisfied13 : satisfiable13 := by
  leanify_values 1

/-- Claim 14, statement (lemma at line 62; no premises):
`\forall x\in \mathbb{R},\ 1\le x\Rightarrow 1\le {x}^{2}` -/
theorem proof14 : obligation14 := by
  leanify_step

/-- Claim 15, statement (proposition at line 66; premises: claim 16, claim 17):
`\forall x\in \mathbb{R},\ 2\le {x}^{2}+2` -/
theorem proof15 : obligation15 := by
  leanify_step

/-- Claim 16, proof step (proof at line 70; no premises):
`\forall x\in \mathbb{R},\ 0\le {x}^{2}` -/
theorem proof16 : obligation16 := by
  leanify_step

/-- Claim 17, proof step (proof at line 70; premises: claim 16):
`\forall x\in \mathbb{R},\ 2\le {x}^{2}+2` -/
theorem proof17 : obligation17 := by
  leanify_step

end SentenceEnds.Proofs
