import GapYonedaUniverses.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapYonedaUniverses.Proofs
open GapYonedaUniverses Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c T
  rcases T with ⟨X,P,f⟩
  exact congrArg (fun g => (⟨X,P,g⟩ : JFYUVSmallYonedaOf C)) ((shrinkYonedaEquiv.{0} (X := X) (P := P)).symm_apply_apply f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c T
  rcases T with ⟨X,P,f⟩
  exact congrArg (fun g => (⟨X,P,g⟩ : JFYUVSmallCoyonedaOf C)) ((shrinkCoyonedaEquiv.{0} (X := Opposite.op X) (P := P)).symm_apply_apply f)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c T
  rcases T with ⟨X,P,f⟩
  exact congrArg (fun g => (⟨X,P,g⟩ : JFYUVLargeYonedaOf C)) ((uliftYonedaEquiv.{1} (X := X) (F := P ⋙ uliftFunctor.{1,0})).symm_apply_apply f)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c T
  rcases T with ⟨X,P,f⟩
  exact congrArg (fun g => (⟨X,P,g⟩ : JFYUVLargeCoyonedaOf C)) ((uliftCoyonedaEquiv.{1} (X := Opposite.op X) (F := P ⋙ uliftFunctor.{1,0})).symm_apply_apply f)⟩

end GapYonedaUniverses.Proofs
