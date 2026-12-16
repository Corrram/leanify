import GapCatJD38.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD38.Proofs
open GapCatJD38 Leanify.Types CategoryTheory

/- compself -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ X _ _
  rfl⟩
/- compmor -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ X Y f
  have h : CategoryTheory.ConnectedComponents.mk X = CategoryTheory.ConnectedComponents.mk Y := Quotient.sound (Zigzag.of_hom f)
  funext Z
  exact congrArg (fun c => CategoryTheory.ConnectedComponents.mk Z = c) h⟩
/- compterm -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro C _ _ Y _ ⟨h⟩
  funext Z
  exact propext ⟨fun _ => trivial, fun _ => Quotient.sound (Zigzag.of_hom (h.from Z))⟩⟩
/- compmap -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ D _ F X Y h
  exact Quotient.sound (zigzag_obj_of_zigzag F (Quotient.exact h))⟩
/- decequiv -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _
  exact (inferInstanceAs ((decomposedTo C).IsEquivalence))⟩
/- codisciso -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro I X Y
  exact ⟨Codiscrete.iso X Y⟩⟩
/- codiscelt -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro I X Y h
  exact congrArg Codiscrete.mk h⟩

end GapCatJD38.Proofs
