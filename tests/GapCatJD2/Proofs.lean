import GapCatJD2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD2.Proofs
open GapCatJD2 Leanify.Types CategoryTheory

/- corefaithful -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ D _ F X Y f
  exact (inferInstanceAs (Core.inclusion C).Faithful)⟩
/- coresurj -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  exact ⟨fun X => ⟨⟨X⟩, ⟨Iso.refl _⟩⟩⟩⟩
/- coreiso -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  exact (inferInstanceAs (IsIso (C := Core _) _))⟩
/- coremap -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ D _ F X Y f h
  refine ⟨fun {X Y} f g e => ?_⟩
  apply Core.hom_ext
  exact h.map_injective (congrArg (fun q => q.iso.hom) e)⟩
/- revto -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _
  exact (inferInstanceAs (MonoidalOpposite.mopEquiv C).functor.IsEquivalence)⟩
/- revof -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C _
  exact (inferInstanceAs (MonoidalOpposite.unmopEquiv C).functor.IsEquivalence)⟩

end GapCatJD2.Proofs
