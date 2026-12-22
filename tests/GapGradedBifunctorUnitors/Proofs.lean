import GapGradedBifunctorUnitors.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGradedBifunctorUnitors.Proofs
open GapGradedBifunctorUnitors Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let _ := S.zero
  let _ := S.dec
  let _ := S.init
  let _ := S.pres
  let _ := CategoryTheory.GradedObject.mapBifunctorLeftUnitor_hasMap S.F S.X S.e S.p S.hp S.Y
  exact congrArg (fun f : S.Y ⟶ S.Y => f S.j) (CategoryTheory.GradedObject.mapBifunctorLeftUnitor S.F S.X S.e S.p S.hp S.Y).inv_hom_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let _ := S.zero
  let _ := S.dec
  let _ := S.init
  let _ := S.pres
  let _ := CategoryTheory.GradedObject.mapBifunctorRightUnitor_hasMap S.F S.X S.e S.p S.hp S.Y
  exact congrArg (fun f : S.Y ⟶ S.Y => f S.j) (CategoryTheory.GradedObject.mapBifunctorRightUnitor S.F S.X S.e S.p S.hp S.Y).inv_hom_id⟩

end GapGradedBifunctorUnitors.Proofs
