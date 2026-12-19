import GapUnblockJB1481.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1481.Proofs
open GapUnblockJB1481 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact mem_compactlySupported.mpr (z.hf.add z.hg)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact mem_compactlySupported.mpr (z.hf.mul_right)⟩

end GapUnblockJB1481.Proofs
