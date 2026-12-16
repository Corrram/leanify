import GapCatJD3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD3.Proofs
open GapCatJD3 Leanify.Types CategoryTheory

/- coreliftfaithful -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ G _ F h
  exact ⟨fun {X Y} f g e => h.map_injective (congrArg (fun q => q.iso.hom) e)⟩⟩
/- coreliftsurj -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ G _ F h
  refine ⟨fun X => ?_⟩
  obtain ⟨g, ⟨e⟩⟩ := h.mem_essImage (⟨X⟩ : Core C)
  exact ⟨g, ⟨(Core.inclusion C).mapIso e⟩⟩⟩
/- freesurj -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ _ _
  exact ⟨fun X => ⟨X.as.as, ⟨Iso.refl _⟩⟩⟩⟩
/- freelift -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ G _ F h
  refine ⟨fun X => ?_⟩
  obtain ⟨c, ⟨e⟩⟩ := h.mem_essImage X
  exact ⟨FreeGroupoid.mk c, ⟨e⟩⟩⟩
/- freelifttwo -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ G _ F ⟨h1, h2⟩
  have h1' : (FreeGroupoid.lift F).Faithful := h1
  have h2' : (FreeGroupoid.of C).Faithful := h2
  have h := Functor.Faithful.comp (FreeGroupoid.of C) (FreeGroupoid.lift F)
  rw [FreeGroupoid.lift_spec] at h
  exact h⟩

end GapCatJD3.Proofs
