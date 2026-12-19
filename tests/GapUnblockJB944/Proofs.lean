import GapUnblockJB944.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB944.Proofs
open GapUnblockJB944 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact map_add Filter.Germ.valueAddHom _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  exact map_mul Filter.Germ.valueMulHom _ _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ z
  exact map_one Filter.Germ.valueRingHom⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ z
  exact map_smul (Filter.Germ.valueₗ (𝕜 := ℝ)) _ _⟩

end GapUnblockJB944.Proofs
