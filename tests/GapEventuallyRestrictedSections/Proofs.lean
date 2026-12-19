import GapEventuallyRestrictedSections.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapEventuallyRestrictedSections.Proofs
open GapEventuallyRestrictedSections Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro C c ⟨h,F,s⟩
  let := h
  exact congrArg (fun z => (⟨h,F,z⟩ : Leanify.Types.JFEvRSQRestrictedOf C)) (F.toEventualRangesSectionsEquiv.left_inv s)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro C c ⟨h,F,s⟩
  let := h
  exact congrArg (fun z => (⟨h,F,z⟩ : Leanify.Types.JFEvRSQOriginalOf C)) (F.toEventualRangesSectionsEquiv.right_inv s)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C hC A
  rfl⟩

end GapEventuallyRestrictedSections.Proofs
