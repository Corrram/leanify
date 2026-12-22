import GapCatJD16.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD16.Proofs
open GapCatJD16 Leanify.Types CategoryTheory

/- bimonforget -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ _
  exact (inferInstanceAs (Comon.forget (Mon C) ⋙ Mon.forget C).Faithful)⟩
/- bimonmon -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ _
  exact (inferInstanceAs (Comon.forget (Mon C)).Faithful)⟩
/- bimoncomon -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ _
  exact ⟨fun {X Y} f g e => Comon.Hom.ext (Mon.Hom.ext (congrArg Comon.Hom.hom e))⟩⟩

end GapCatJD16.Proofs
