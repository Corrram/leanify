import GapSummandIndices.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSummandIndices.Proofs
open GapSummandIndices Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i U i h X e
  change i.1 = U at h
  subst U X
  exact ⟨i.2,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i f h i
  exact ⟨f.2.2.φ i⟩⟩

end GapSummandIndices.Proofs
