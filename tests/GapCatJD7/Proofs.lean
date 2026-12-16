import GapCatJD7.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD7.Proofs
open GapCatJD7 Leanify.Types CategoryTheory

/- thinfull -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ _ _
  exact ⟨fun {X Y} f => ⟨(show Nonempty (X ⟶ Y) from leOfHom f).some, Subsingleton.elim _ _⟩⟩⟩
/- thinsurj -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ _ _
  exact ⟨fun X => Quotient.inductionOn X fun c => ⟨c, ⟨Iso.refl _⟩⟩⟩⟩
/- thinmap -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ D _ F h
  refine ⟨fun {X Y} => ?_⟩
  refine Quotient.inductionOn₂ X Y fun a b f => ?_
  have g : Nonempty (F.obj a ⟶ F.obj b) := leOfHom f
  have h' : Functor.Full F := h
  exact ⟨homOfLE ⟨Functor.preimage F g.some⟩, Subsingleton.elim _ _⟩⟩
/- thinmapsurj -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ D _ F h
  refine ⟨fun X => Quotient.inductionOn X fun d => ?_⟩
  obtain ⟨c, ⟨e⟩⟩ := h.mem_essImage d
  exact ⟨ThinSkeleton.mk c, ⟨(toThinSkeleton D).mapIso e⟩⟩⟩
/- adjcomonad -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ D _ L R T ⟨h, _⟩
  exact ⟨h⟩⟩

end GapCatJD7.Proofs
