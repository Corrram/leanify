import GapHomHC3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapHomHC3.Proofs
open GapHomHC3 Leanify.Types

theorem proof0 : obligation0 := ⟨by unfold meaningful0; trivial, by
  unfold claim0; intro C _ _ K L f h; exact ⟨HomotopyEquiv.ofIso (CategoryTheory.asIso f), rfl⟩⟩
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro C _ _ D _ _ F hF K n hn; exact ⟨hn, fun _ => hF⟩, by
  unfold claim1; intro C _ _ D _ _ F hF K n _ h; rw [HCCochainMapOf, dite_eq_left hF]; exact HomologicalComplex.ExactAt.of_isZero (F.map_isZero h)⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro C _ _ y z hz; exact ⟨hz, fun _ => hz⟩, by
  unfold claim2; intro C _ _ K n _ h; apply HomologicalComplex.ExactAt.of_isZero; show CategoryTheory.Limits.IsZero (K.X (⌊(0:ℝ)⌋ + ⌊n⌋)); rw [Int.floor_zero, zero_add]; exact h⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; trivial, by
  unfold claim3; intro C _ _ K n _ h; exact (K.isGE_iff _).2 fun i hi => HomologicalComplex.ExactAt.of_isZero (K.isZero_of_isStrictlyGE _ i hi)⟩

theorem proof4 : obligation4 := ⟨by unfold meaningful4; trivial, by
  unfold claim4; intro C _ _ K n _ h; exact ⟨_, h⟩⟩
theorem proof5 : obligation5 := ⟨by unfold meaningful5; trivial, by
  unfold claim5; intro C _ _ K n _ h; exact (K.isLE_iff _).2 fun i hi => HomologicalComplex.ExactAt.of_isZero (K.isZero_of_isStrictlyLE _ i hi)⟩

end GapHomHC3.Proofs
