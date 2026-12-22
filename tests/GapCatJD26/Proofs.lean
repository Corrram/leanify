import GapCatJD26.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD26.Proofs
open GapCatJD26 Leanify.Types CategoryTheory

/- flipequiv -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _
  exact (inferInstanceAs (Square.flipEquivalence (C := C)).functor.IsEquivalence)⟩
/- lconesurj -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; rename_i h; exact h.1, by
  unfold claim1
  intro C _ D _ F Z ⟨h, hF⟩
  rw [dite_eq_left h]
  have hF : Functor.EssSurj F := hF
  exact ⟨fun Y => ⟨WithInitial.of (Functor.objPreimage F Y), ⟨Functor.objObjPreimageIso F Y⟩⟩⟩⟩
/- lconefaithful -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; assumption, by
  unfold claim2
  intro C _ D _ F Z ⟨h, hF⟩
  rw [dite_eq_left h] at hF
  exact ⟨fun {X Y} f g e => hF.map_injective (X := WithInitial.of X) (Y := WithInitial.of Y) (a₁ := f) (a₂ := g) e⟩⟩
/- rconesurj -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; rename_i h; exact h.1, by
  unfold claim3
  intro C _ D _ F Z ⟨h, hF⟩
  rw [dite_eq_left h]
  have hF : Functor.EssSurj F := hF
  exact ⟨fun Y => ⟨WithTerminal.of (Functor.objPreimage F Y), ⟨Functor.objObjPreimageIso F Y⟩⟩⟩⟩
/- rconefaithful -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; assumption, by
  unfold claim4
  intro C _ D _ F Z ⟨h, hF⟩
  rw [dite_eq_left h] at hF
  exact ⟨fun {X Y} f g e => hF.map_injective (X := WithTerminal.of X) (Y := WithTerminal.of Y) (a₁ := f) (a₂ := g) e⟩⟩

end GapCatJD26.Proofs
