import GapCatJD20.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD20.Proofs
open GapCatJD20 Leanify.Types CategoryTheory

/- freethin -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro I P Q f g
  exact Subsingleton.elim f g⟩
/- freeiso -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro I P Q f g
  exact (inferInstanceAs (IsIso (C := FreeMonoidalCategory I) f))⟩
/- freeassoc -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro I P Q R S T U V _ ⟨h1, h2, h3, h4⟩
  subst h1 h2 h3 h4
  exact ⟨MonoidalCategory.associator (C := FreeMonoidalCategory I) P Q R⟩⟩
/- freeunit -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro I P _ _ S _ U _ i ⟨h1, h2, h3⟩
  subst h3 h2
  exact ⟨MonoidalCategory.leftUnitor (C := FreeMonoidalCategory I) P⟩⟩
/- freefaithful -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ _ I X
  exact ⟨fun {A B} f g _ => Subsingleton.elim f g⟩⟩
/- freesurjective -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C _ _ I X h
  refine ⟨fun Y => ?_⟩
  obtain ⟨i, hi⟩ := h Y
  exact ⟨FreeMonoidalCategory.of i, ⟨eqToIso hi⟩⟩⟩

end GapCatJD20.Proofs
