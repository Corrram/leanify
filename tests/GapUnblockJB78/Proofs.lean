import GapUnblockJB78.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB78.Proofs
open GapUnblockJB78 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ Y _ f h
  exact ⟨⟨f, h.continuousGeneratedBy⟩, rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X
  exact (JBArcReplacementOf X).property⟩

end GapUnblockJB78.Proofs
