import GapCategoryPresentations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCategoryPresentations.Proofs
open GapCategoryPresentations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.2.1
  let _ := Localization.essSurj A.1.Q' A.1
  exact ⟨_, ⟨A.1.Q'.objObjPreimageIso A.2.2⟩⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC h A
  exact ConcreteCategory.hom_surjective A.2.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C A
  change Option C at A
  cases A with
  | none => exact ⟨Limits.WidePushoutShape.Hom.id _⟩
  | some i => exact ⟨Limits.WidePushoutShape.Hom.init i⟩⟩

end GapCategoryPresentations.Proofs
