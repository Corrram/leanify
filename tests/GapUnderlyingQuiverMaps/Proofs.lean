import GapUnderlyingQuiverMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnderlyingQuiverMaps.Proofs
open GapUnderlyingQuiverMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c D d F G h
  apply CategoryTheory.Functor.toPrefunctor_injective
  exact h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c D d F G h
  apply CategoryTheory.Functor.toPrefunctor_injective
  exact congrArg CategoryTheory.ReflPrefunctor.toPrefunctor h⟩

end GapUnderlyingQuiverMaps.Proofs
