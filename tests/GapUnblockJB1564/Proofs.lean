import GapUnblockJB1564.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1564.Proofs
open GapUnblockJB1564 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.ps
  exact congrArg (fun U : TopologicalSpace.Opens E => (↑U : Set E)) ((PrespectralSpace.opensEquiv (X := E)).symm_apply_apply z.U)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  rfl⟩

end GapUnblockJB1564.Proofs
