import GapUnblockJB118.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB118.Proofs
open GapUnblockJB118 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K
  obtain ⟨L, ⟨n,h⟩, e⟩ := (CategoryTheory.ObjectProperty.strictMap_iff _ _ _).mp K.property
  exact ⟨L,n,h,e⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro a
  exact CochainComplex.HomComplex.CohomologyClass.mk_surjective a.2.2.2⟩

end GapUnblockJB118.Proofs
