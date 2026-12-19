import GapYonedaGroupMorphisms.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapYonedaGroupMorphisms.Proofs
open GapYonedaGroupMorphisms Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h A
  rcases A with ⟨X,Y,f⟩
  exact congrArg (fun g => (⟨X,Y,g⟩ : Leanify.Types.JFYGmQGrpArrowOf C)) (CategoryTheory.yonedaGrpFullyFaithful.preimage_map f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h A
  rcases A with ⟨X,Y,f⟩
  exact congrArg (fun g => (⟨X,Y,g⟩ : Leanify.Types.JFYGmQAddGrpArrowOf C)) (CategoryTheory.yonedaAddGrpFullyFaithful.preimage_map f)⟩

end GapYonedaGroupMorphisms.Proofs
