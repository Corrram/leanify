import GapCatJD44.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD44.Proofs
open GapCatJD44 Leanify.Types CategoryTheory

/- partlunique -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro C _ D _ F _ X Y Z ⟨⟨h⟩, ⟨k⟩⟩
  exact ⟨h.uniqueUpToIso k⟩⟩
/- partladj -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro C _ D _ F G X _ _ ⟨h⟩
  exact ⟨h.corepresentableBy X⟩⟩
/- partldom -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro C _ D _ F _ X Y _ ⟨h⟩
  exact h.isCorepresentable⟩
/- partlall -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ D _ F _ _ _ _ h
  exact Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top (funext fun X => by have := congrFun h X; exact this)⟩
/- partrunique -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro C _ D _ F _ X Y Z ⟨⟨h⟩, ⟨k⟩⟩
  exact ⟨h.uniqueUpToIso k⟩⟩
/- partradj -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro C _ D _ F G X _ _ ⟨h⟩
  exact ⟨h.representableBy X⟩⟩
/- partrdom -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro C _ D _ F _ X Y _ ⟨h⟩
  exact h.isRepresentable⟩
/- partrall -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro C _ D _ F _ _ _ _ h
  exact Functor.isLeftAdjoint_of_rightAdjointObjIsDefined_eq_top (funext fun X => by have := congrFun h X; exact this)⟩

end GapCatJD44.Proofs
