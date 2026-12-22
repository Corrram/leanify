import GapMappedPresieveFamilies.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMappedPresieveFamilies.Proofs
open GapMappedPresieveFamilies Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S h
  exact Presieve.FamilyOfElements.Compatible.map S.f h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S h
  exact Presieve.FamilyOfElements.IsAmalgamation.map S.f h⟩

end GapMappedPresieveFamilies.Proofs
