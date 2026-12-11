import StatementShapes.Article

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

namespace StatementShapes.Proofs
open StatementShapes

/-- Claim 0, statement (lemma at line 19; no premises):
`\forall x\in \mathbb{R},\ 0\le x\Leftrightarrow \lvert x\rvert=x` -/
theorem proof0 : obligation0 := by
  leanify_step

/-- Claim 1, statement (lemma at line 23; no premises):
`\forall x\in \mathbb{R},\ x\in \mathbb{Z}\Rightarrow (1\le x\Leftrightarrow 0<x)` -/
theorem proof1 : obligation1 := by
  intro_premises
  refine ⟨by unfold meaningful1; definedness [], ?_⟩
  unfold claim1
  intro x ⟨k, hk⟩
  subst hk
  constructor
  · intro h; linarith
  · intro h
    have h1 : (0 : ℤ) < k := by exact_mod_cast h
    have h2 : (1 : ℤ) ≤ k := h1
    exact_mod_cast h2

/-- The hypotheses of claim 1 can hold together:
`\exists x\in \mathbb{R},\ x\in \mathbb{Z}` -/
theorem satisfied1 : satisfiable1 := by
  leanify_values 1

/-- Claim 2, statement (lemma at line 23; no premises):
`\forall x\in \mathbb{R},\ x\in \mathbb{Z}\Rightarrow (0<x\Leftrightarrow 0\le x-1)` -/
theorem proof2 : obligation2 := by
  intro_premises
  refine ⟨by unfold meaningful2; definedness [], ?_⟩
  unfold claim2
  intro x ⟨k, hk⟩
  subst hk
  constructor
  · intro h
    have h1 : (0 : ℤ) < k := by exact_mod_cast h
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k from h1)
    linarith
  · intro h; linarith

/-- Claim 3, statement (lemma at line 29; no premises):
`\forall x\in \mathbb{R},\ 1<x\Rightarrow 1<{x}^{2}` -/
theorem proof3 : obligation3 := by
  leanify_step

/-- The hypotheses of claim 3 can hold together:
`\exists x\in \mathbb{R},\ 1<x` -/
theorem satisfied3 : satisfiable3 := by
  leanify_values 2

/-- Claim 4, statement (lemma at line 29; no premises):
`\forall x\in \mathbb{R},\ 1<x\Rightarrow x<{x}^{3}` -/
theorem proof4 : obligation4 := by
  intro_premises
  refine ⟨by unfold meaningful4; definedness [], ?_⟩
  unfold claim4
  intro x hx
  have h1 : 0 < x ^ 2 - 1 := by nlinarith
  nlinarith [mul_pos (by linarith : (0 : ℝ) < x) h1]

/-- Claim 5, statement (lemma at line 33; no premises):
`\forall x\in \mathbb{R},\ x\in \mathbb{Z}\Rightarrow (\forall y\in \mathbb{R},\ y\in \mathbb{Z}\land x<y\Rightarrow x+1\le y)` -/
theorem proof5 : obligation5 := by
  leanify_step

/-- The hypotheses of claim 5 can hold together:
`\exists x\in \mathbb{R},\ x\in \mathbb{Z}\land (\exists y\in \mathbb{R},\ y\in \mathbb{Z}\land x<y)` -/
theorem satisfied5 : satisfiable5 := by
  leanify_values 0 1

/-- Claim 6, statement (lemma at line 33; no premises):
`\forall x\in \mathbb{R},\ x\in \mathbb{Z}\Rightarrow (\forall y\in \mathbb{R},\ y\in \mathbb{Z}\land x<y\Rightarrow 1\le y-x)` -/
theorem proof6 : obligation6 := by
  leanify_step

/-- Claim 7, statement (theorem at line 41; no premises):
`\forall x\in \mathbb{R}\to \mathbb{R},\ (\forall z\in \mathbb{R},\ {z}^{2}\le x(z))\Rightarrow 1\le x(1)` -/
theorem proof7 : obligation7 := by
  leanify_step

/-- The hypotheses of claim 7 can hold together:
`\exists x\in \mathbb{R}\to \mathbb{R},\ \forall z\in \mathbb{R},\ {z}^{2}\le x(z)` -/
theorem satisfied7 : satisfiable7 := by
  leanify_values (fun z : ℝ => z ^ 2)

/-- Claim 8, statement (theorem at line 45; no premises):
`\forall x\in \mathbb{R}\to \mathbb{R},\ \operatorname{continuous}(x)\text{ on }\{s:\top\}\land x(0)=1\Rightarrow x(0)+x(0)=2` -/
theorem proof8 : obligation8 := by
  leanify_step

/-- The hypotheses of claim 8 can hold together:
`\exists x\in \mathbb{R}\to \mathbb{R},\ \operatorname{continuous}(x)\text{ on }\{s:\top\}\land x(0)=1` -/
theorem satisfied8 : satisfiable8 := by
  unfold satisfiable8
  exact ⟨fun _ => 1, continuousOn_const, rfl⟩

/-- Claim 9, statement (lemma at line 54; no premises):
`\operatorname{bounded}((x\in \mathbb{R}\mapsto \begin{cases}\frac{1}{x+1}&x\in \mathbb{N}\\0&\text{otherwise}\end{cases}))\text{ on }\{x:x\in \mathbb{N}\}` -/
theorem proof9 : obligation9 := by
  intro_premises
  refine ⟨?_, ?_⟩
  · unfold meaningful9
    intro x hx h
    have := Leanify.Prelude.isNat.nonneg hx
    linarith
  unfold claim9 Leanify.Prelude.boundedOn
  constructor
  · refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx' : Leanify.Prelude.isNat x := hx
    have h0 : 0 ≤ x := Leanify.Prelude.isNat.nonneg hx'
    simp only [hx', ↓reduceIte]
    rw [div_le_one (by linarith)]
    linarith
  · refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx' : Leanify.Prelude.isNat x := hx
    have h0 : 0 ≤ x := Leanify.Prelude.isNat.nonneg hx'
    simp only [hx', ↓reduceIte]
    positivity

/-- Claim 10, statement (lemma at line 58; no premises):
`\operatorname{nonincreasing}((x\in \mathbb{R}\mapsto \begin{cases}\frac{1}{{2}^{x}}&x\in \mathbb{N}\\0&\text{otherwise}\end{cases}))\text{ on }\{x:x\in \mathbb{N}\}` -/
theorem proof10 : obligation10 := by
  intro_premises
  refine ⟨?_, ?_⟩
  · unfold meaningful10
    intro x hx
    refine ⟨⟨Leanify.Prelude.isNat.isInt hx, Or.inl (by norm_num)⟩, ?_⟩
    unfold Leanify.Prelude.zpow
    exact (zpow_pos (by norm_num) _).ne'
  unfold claim10 Leanify.Prelude.antitoneOn
  intro a ha b hb hab
  have ha' : Leanify.Prelude.isNat a := ha
  have hb' : Leanify.Prelude.isNat b := hb
  simp only [ha', hb', ↓reduceIte]
  unfold Leanify.Prelude.zpow
  apply one_div_le_one_div_of_le (zpow_pos (by norm_num) _)
  exact zpow_le_zpow_right₀ (by norm_num) (Int.floor_le_floor hab)

/-- Claim 11, statement (lemma at line 64; no premises):
`\forall x\in \mathbb{R}\to \mathbb{R},\ (\forall s\in \mathbb{R},\ \neg (s\in \mathbb{Z}\land 0\le s)\Rightarrow x(s)=0)\land (\forall s\in \mathbb{R},\ s\in \mathbb{N}\Rightarrow 1\le x(s))\Rightarrow (\forall y\in \mathbb{R},\ y\in \mathbb{N}\Rightarrow x(y)\le {x(y)}^{2})` -/
theorem proof11 : obligation11 := by
  intro_premises
  refine ⟨by unfold meaningful11; definedness [], ?_⟩
  unfold claim11
  intro a ⟨_, h1⟩ y hy
  have := h1 y hy
  nlinarith

/-- The hypotheses of claim 11 can hold together:
`\exists x\in \mathbb{R}\to \mathbb{R},\ ((\forall s\in \mathbb{R},\ \neg (s\in \mathbb{Z}\land 0\le s)\Rightarrow x(s)=0)\land (\forall s\in \mathbb{R},\ s\in \mathbb{N}\Rightarrow 1\le x(s)))\land (\exists y\in \mathbb{R},\ y\in \mathbb{N})` -/
theorem satisfied11 : satisfiable11 := by
  unfold satisfiable11
  classical
  refine ⟨fun s => if Leanify.Prelude.isInt s ∧ 0 ≤ s then 1 else 0, ⟨fun s hs => ?_, fun s hs => ?_⟩, 0, 0, by simp⟩
  · simp only [hs, ↓reduceIte]
  · have h : Leanify.Prelude.isInt s ∧ 0 ≤ s := ⟨Leanify.Prelude.isNat.isInt hs, Leanify.Prelude.isNat.nonneg hs⟩
    simp [h.1, h.2]

/-- Claim 12, statement (lemma at line 70; no premises):
`\forall x\in \mathbb{R}\to \mathbb{R},\ (\forall s\in \mathbb{R},\ \neg (s\in \mathbb{Z}\land 0\le s)\Rightarrow x(s)=0)\land (\operatorname{nondecreasing}(x)\text{ on }\{t:t\in \mathbb{N}\}\lor \operatorname{nonincreasing}(x)\text{ on }\{t:t\in \mathbb{N}\})\Rightarrow \operatorname{nondecreasing}(x)\text{ on }\{y:y\in \mathbb{N}\}\lor \operatorname{nonincreasing}(x)\text{ on }\{y:y\in \mathbb{N}\}` -/
theorem proof12 : obligation12 := by
  leanify_step

/-- The hypotheses of claim 12 can hold together:
`\exists x\in \mathbb{R}\to \mathbb{R},\ (\forall s\in \mathbb{R},\ \neg (s\in \mathbb{Z}\land 0\le s)\Rightarrow x(s)=0)\land (\operatorname{nondecreasing}(x)\text{ on }\{t:t\in \mathbb{N}\}\lor \operatorname{nonincreasing}(x)\text{ on }\{t:t\in \mathbb{N}\})` -/
theorem satisfied12 : satisfiable12 := by
  unfold satisfiable12
  exact ⟨fun _ => 0, fun _ _ => rfl, Or.inl monotoneOn_const⟩

/-- Claim 13, statement (lemma at line 74; no premises):
`\forall x\in \mathbb{R}\to \mathbb{R},\ (\forall s\in \mathbb{R},\ \neg (s\in \mathbb{Z}\land 0\le s)\Rightarrow x(s)=0)\land (\forall s\in \mathbb{R},\ s\in \mathbb{N}\Rightarrow s\le x(s))\Rightarrow (\forall y\in \mathbb{R},\ \top\Rightarrow (\exists z\in \mathbb{R},\ (z\in \mathbb{N}\land z\in \mathbb{N})\land y\le z))\land (\forall y\in \mathbb{R},\ \exists z\in \mathbb{R},\ \top\land (\forall s\in \mathbb{R},\ (s\in \mathbb{N}\land s\in \mathbb{N})\land z\le s\Rightarrow y<x(s)))` -/
theorem proof13 : obligation13 := by
  intro_premises
  refine ⟨by unfold meaningful13; definedness [], ?_⟩
  unfold claim13
  intro a ⟨_, h1⟩
  constructor
  · intro y _
    refine ⟨((Nat.ceil y : ℕ) : ℝ), ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, Nat.le_ceil y⟩
  · intro M
    refine ⟨M + 1, trivial, fun s ⟨⟨hs, _⟩, hle⟩ => ?_⟩
    have := h1 s hs
    linarith

/-- The hypotheses of claim 13 can hold together:
`\exists x\in \mathbb{R}\to \mathbb{R},\ (\forall s\in \mathbb{R},\ \neg (s\in \mathbb{Z}\land 0\le s)\Rightarrow x(s)=0)\land (\forall s\in \mathbb{R},\ s\in \mathbb{N}\Rightarrow s\le x(s))` -/
theorem satisfied13 : satisfiable13 := by
  unfold satisfiable13
  classical
  refine ⟨fun s => if Leanify.Prelude.isInt s ∧ 0 ≤ s then s else 0, fun s hs => ?_, fun s hs => ?_⟩
  · simp only [hs, ↓reduceIte]
  · have h : Leanify.Prelude.isInt s ∧ 0 ≤ s := ⟨Leanify.Prelude.isNat.isInt hs, Leanify.Prelude.isNat.nonneg hs⟩
    simp [h.1, h.2]

end StatementShapes.Proofs
