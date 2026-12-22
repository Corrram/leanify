import GapUnblockJB930.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB930.Proofs
open GapUnblockJB930 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ z
  exact SSet.Truncated.HomotopyCategory.lift_map_homMk z.obj z.arr z.unit z.comp z.e⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ z
  exact (SSet.Truncated.HomotopyCategory.functorEquiv (X := z.X) (C := C)).symm_apply_apply _⟩

end GapUnblockJB930.Proofs
