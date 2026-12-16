import GapCatJD19.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD19.Proofs
open GapCatJD19 Leanify.Types CategoryTheory

/- centreforget -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ _ _ _ _ _
  exact ⟨fun {X Y} f g e => Center.Hom.ext e⟩⟩
/- centreconserv -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ _ _ _ _ _
  exact (inferInstanceAs (Center.forget C).ReflectsIsomorphisms)⟩
/- centrebraid -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ P Q R S _ ⟨hR, hS⟩
  subst hR hS
  exact ⟨Center.braiding P Q⟩⟩
/- centreunit -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ _ P _ R _ U ⟨hU, hR⟩
  subst hR hU
  exact ⟨MonoidalCategory.leftUnitor (C := Center C) P⟩⟩
/- centrehalf -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intros
  exact (inferInstanceAs (IsIso (Iso.hom _)))⟩
/- centreof -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C _ _ _
  exact ⟨fun {X Y} f g e => congrArg Center.Hom.f e⟩⟩

end GapCatJD19.Proofs
