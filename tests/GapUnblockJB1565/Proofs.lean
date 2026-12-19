import GapUnblockJB1565.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1565.Proofs
open GapUnblockJB1565 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.ps
  exact (PrespectralSpace.opensEquiv (X := E)).apply_symm_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.ps
  exact (PrespectralSpace.opensEquiv (X := E)).le_iff_le⟩

end GapUnblockJB1565.Proofs
