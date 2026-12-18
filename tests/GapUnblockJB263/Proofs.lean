import GapUnblockJB263.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB263.Proofs
open GapUnblockJB263 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ Y _ f
  exact f.edist_eq'⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ Y _ f s h
  rw [funext h]
  exact f.comap_cobounded_le'⟩

end GapUnblockJB263.Proofs
