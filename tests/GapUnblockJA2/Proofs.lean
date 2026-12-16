import GapUnblockJA2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA2.Proofs
open GapUnblockJA2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro R _ G _ g r x rfl; simp⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro R _ M _ a b x y ⟨rfl, rfl⟩; simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; rintro S _ R _ G _ s t a b ⟨φ, rfl⟩; exact ⟨φ.toAddMonoidHom, rfl⟩, by
  unfold claim2; rintro S _ R _ G _ x y g f ⟨φ, rfl⟩ rfl
  have h : ∃ ψ : R →+ S, ⇑ψ = ⇑φ := ⟨φ.toAddMonoidHom, rfl⟩
  rw [dite_eq_left h, ← congrFun h.choose_spec (x.coeff g)]; simp⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro R _ M _ N _ φ - a x rfl; simp [AddMonoidAlgebra.of'_apply]⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro R _ M _ x A B ⟨h, hs⟩; exact AddMonoidAlgebra.supported_mono hs h⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro R _ M _ a x rfl c hc
  simpa using Finsupp.support_single_subset hc⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro R _ M _ I _ D a x d ⟨h, rfl⟩; exact Finset.le_sup (f := D) (Finsupp.mem_support_iff.mpr h)⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; intros; assumption, by
  unfold claim7; rintro R _ M _ I _ D - x ⟨-, h⟩; exact h⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro R _ M _ I _ D i a x ⟨h, hx⟩; exact (AddMonoidAlgebra.mem_gradeBy_iff R D i x).1 h (Finsupp.mem_support_iff.mpr hx)⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; rintro R _ M _ a b x z rfl; exact AddMonoidAlgebra.coeff_modOf_self_add x a b⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; rintro R _ M _ a b x y rfl; exact AddMonoidAlgebra.coeff_divOf _ _ _⟩

end GapUnblockJA2.Proofs
