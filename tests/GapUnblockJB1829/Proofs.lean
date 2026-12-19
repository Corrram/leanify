import GapUnblockJB1829.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1829.Proofs
open GapUnblockJB1829 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.hk
  exact z.k.disintegrate z.k.condKernelUnitReal⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.hk
  exact z.k.disintegrate z.k.condKernelUnitBorel⟩

end GapUnblockJB1829.Proofs
