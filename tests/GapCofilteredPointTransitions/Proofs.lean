import GapCofilteredPointTransitions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCofilteredPointTransitions.Proofs
open GapCofilteredPointTransitions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let : CategoryTheory.InitiallySmall.{0} S.N := ⟨S.N, inferInstance, CategoryTheory.Functor.id S.N, inferInstance⟩
  let := S.cof
  let := S.col
  exact CategoryTheory.GrothendieckTopology.Point.toPresheafFiberOfIsCofiltered_w S.p S.hp S.f S.P⟩

end GapCofilteredPointTransitions.Proofs
