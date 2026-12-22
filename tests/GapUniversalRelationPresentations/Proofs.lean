import GapUniversalRelationPresentations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUniversalRelationPresentations.Proofs
open GapUniversalRelationPresentations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h S
  let := h.out S.1 S.2.1
  let := S.2.2.2.2.isEquivalenceRelation
  exact CategoryTheory.IsUniversallyEffectiveEquivalenceRelationCategory.isUniversallyEffectiveEquivalenceRelation S.2.2.1 S.2.2.2.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC S
  exact S.2.2.2.2.isEquivalenceRelation⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c S h
  obtain ⟨⟨e⟩⟩ := h
  exact ⟨⟨e.toEffectiveEquivalenceRelation⟩⟩⟩

end GapUniversalRelationPresentations.Proofs
