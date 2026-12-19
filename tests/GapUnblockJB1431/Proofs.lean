import GapUnblockJB1431.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1431.Proofs
open GapUnblockJB1431 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.ca
  let _ := z.po
  let _ := z.so
  exact (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap z.φ).map_cstarMatrix_nonneg z.M z.hm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.ca
  let _ := z.po
  let _ := z.so
  exact map_add (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap z.φ) _ _⟩

end GapUnblockJB1431.Proofs
