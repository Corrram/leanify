import GapUnblockJA52.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA52.Proofs
open GapUnblockJA52 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X R _ L _ _ _ _ f x y ⟨rfl, rfl⟩; rw [map_add, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply]⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X R _ u v _ L _ _ f _ rfl _ rfl rfl; exact LieHom.map_lie _ u v⟩

end GapUnblockJA52.Proofs
