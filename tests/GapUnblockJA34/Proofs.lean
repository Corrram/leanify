import Mathlib.AlgebraicGeometry.Morphisms.Flat
import GapUnblockJA34.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA34.Proofs
open GapUnblockJA34 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro P V W h h' s
  have e : JFMorPropertyOf V = JFMorPropertyOf W := (@h.eq_affineLocally').trans (@h'.eq_affineLocally').symm
  exact iff_of_eq (congrFun (congrFun (congrFun e s.1) s.2.1) s.2.2)⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro P W h hl
  exact ⟨hl, by ext X Y f; exact h ⟨X, Y, f⟩⟩⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro W P rfl h
  have e : JFMorPropertyOf W = @AlgebraicGeometry.Flat := by
    ext X Y f; exact (h ⟨X, Y, f⟩).trans (AlgebraicGeometry.Flat.iff_flat_stalkMap f).symm
  rw [e]; exact (inferInstance : AlgebraicGeometry.HasRingHomProperty @AlgebraicGeometry.Flat RingHom.Flat)⟩

end GapUnblockJA34.Proofs
