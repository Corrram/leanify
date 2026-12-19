import GapUnblockJB889.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB889.Proofs
open GapUnblockJB889 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ z
  exact Matrix.SpecialLinearGroup.toLin'_equiv.symm_apply_apply _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ z
  exact map_inv _ _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ z
  exact SpecialLinearGroup.centerEquivRootsOfUnity.symm_apply_apply z.u⟩

end GapUnblockJB889.Proofs
