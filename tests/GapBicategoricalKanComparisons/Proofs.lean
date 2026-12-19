import GapBicategoricalKanComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBicategoricalKanComparisons.Proofs
open GapBicategoricalKanComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A h
  let _ := A.given
  have t : CategoryTheory.Bicategory.Lan.CommuteWith A.f A.g A.h := h
  have e : CategoryTheory.Bicategory.HasLeftKanExtension A.f (A.g ≫ A.h) := inferInstance
  exact ⟨e, ⟨CategoryTheory.Bicategory.Lan.CommuteWith.lanCompIso A.f A.g A.h⟩⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A h
  let _ := A.given
  have t : CategoryTheory.Bicategory.LanLift.CommuteWith A.f A.g A.h := h
  have e : CategoryTheory.Bicategory.HasLeftKanLift A.f (A.h ≫ A.g) := inferInstance
  exact ⟨e, ⟨CategoryTheory.Bicategory.LanLift.CommuteWith.lanLiftCompIso A.f A.g A.h⟩⟩⟩

end GapBicategoricalKanComparisons.Proofs
