import GapUnblockJB1318.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1318.Proofs
open GapUnblockJB1318 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact Affine.Simplex.setInterior_reindex z.I z.s z.e⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact Affine.Simplex.affineCombination_mem_setInterior_iff z.hw⟩

end GapUnblockJB1318.Proofs
