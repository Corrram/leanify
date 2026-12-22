import GapYonedaSections.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapYonedaSections.Proofs
open GapYonedaSections Leanify.Types CategoryTheory

theorem yonedaIndex {C : Type} [Leanify.Types.SmallCategory C] (P : JFIDPairOf C) :
    JFIDRepresentOf P = JFIDIndexOf P := by
  exact congrArg (fun x => (⟨P.1,P.2.2.1,x⟩ : JFIDSectionOf C)) (yonedaEquiv.apply_symm_apply _)
theorem yonedaImage {C : Type} [Leanify.Types.SmallCategory C] (P : JFIDLiftOf C) :
    JFIDImageOf P = JFIDPrescribedOf P :=
  congrArg (fun x => (⟨P.1,P.2.2.2.1,x⟩ : JFIDSectionOf C)) (P.2.2.2.2.2.app_val)
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply yonedaIndex⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply yonedaImage⟩

end GapYonedaSections.Proofs
