import GapRestrictedYonedaCocones.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRestrictedYonedaCocones.Proofs
open GapRestrictedYonedaCocones Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  obtain ⟨D,F,P,Y,a⟩ := A
  exact congrArg (fun z => (⟨D,F,P,Y,z⟩ : Leanify.Types.JFYoCQPresentationOf C)) ((CategoryTheory.Presheaf.restrictedULiftYonedaHomEquiv'.{0} F P Y).symm_apply_apply a)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c B
  obtain ⟨D,F,P,Y,b⟩ := B
  exact congrArg (fun z => (⟨D,F,P,Y,z⟩ : Leanify.Types.JFYoCQMapOf C)) ((CategoryTheory.Presheaf.restrictedULiftYonedaHomEquiv'.{0} F P Y).apply_symm_apply b)⟩

end GapRestrictedYonedaCocones.Proofs
