import GapYonedaCollectionProjections.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapYonedaCollectionProjections.Proofs
open GapYonedaCollectionProjections Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  exact OverPresheafAux.YonedaCollection.mk_fst (F := S.F) S.s S.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC S
  exact congrArg (fun t : CategoryTheory.yoneda.obj S.X ⟶ S.A => CategoryTheory.yonedaEquiv t) (OverPresheafAux.YonedaCollection.mk_fst (F := S.F) S.s S.x)⟩

end GapYonedaCollectionProjections.Proofs
