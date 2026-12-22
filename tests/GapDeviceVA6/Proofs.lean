import GapDeviceVA6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes (or about a scheme of Mathlib), so its
statement is Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceVA6.Proofs
open GapDeviceVA6 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ M _ _ N _ _ q ⟨ψ, e⟩; subst e; exact QuadraticMap.map_zero ψ⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ M _ _ N _ _ q B x ⟨hB, hq⟩
  have h : ∃ φ : LinearMap.BilinMap R M N, ∀ x y, φ x y = B x y := ⟨hB.toLinearMap, fun _ _ => rfl⟩
  rw [hq, dite_eq_left h]; exact h.choose_spec x x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ M _ _ N _ _ q B x y hB
  split_ifs at hB with h
  · subst hB
    let _ : Invertible (2 : Module.End R N) := h.2.invertible
    change QuadraticMap.associatedHom R h.1.choose x y = QuadraticMap.associatedHom R h.1.choose y x
    rw [QuadraticMap.associated_apply, QuadraticMap.associated_apply, add_comm y x, sub_right_comm]
  · subst hB; rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ M _ _ N _ _ p s ⟨φ, ψ, hp, _⟩; subst hp; exact QuadraticMap.map_zero φ⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ M _ _ N _ _ x p s f ⟨φ, ψ, e, hp, hs, hf⟩; subst hp hs hf; exact e.map_app x⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro I _ R _ v w h
  simp [h]⟩

end GapDeviceVA6.Proofs
