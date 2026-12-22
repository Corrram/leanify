import GapCatJD23.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD23.Proofs
open GapCatJD23 Leanify.Types CategoryTheory

/- trivgrp -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _
  exact ⟨Limits.IsInitial.ofUnique (Grp.trivial C)⟩⟩
/- trivgrpterm -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _
  exact ⟨Limits.IsTerminal.ofUnique (Grp.trivial C)⟩⟩
/- trivaddgrp -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _
  exact ⟨Limits.IsInitial.ofUnique (AddGrp.trivial C)⟩⟩
/- trivaddgrpterm -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ _
  exact ⟨Limits.IsTerminal.ofUnique (AddGrp.trivial C)⟩⟩
/- trivcommgrp -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ _ _
  exact ⟨Limits.IsInitial.ofUnique (CommGrp.trivial C)⟩⟩
/- trivcommgrpterm -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C _ _ _
  exact ⟨Limits.IsTerminal.isTerminalOfObj (CommGrp.forget₂Grp C) _ (Limits.IsTerminal.ofUnique (Grp.trivial C))⟩⟩

end GapCatJD23.Proofs
