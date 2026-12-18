import GapUnblockJB246.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB246.Proofs
open GapUnblockJB246 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _ K
  let := K.h
  exact ⟨(HomologicalComplexUpToQuasiIso.homologyFunctorFactors C K.c K.i).app K.X⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ f
  rfl⟩

end GapUnblockJB246.Proofs
