import GapUnblockJB1609.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1609.Proofs
open GapUnblockJB1609 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.fin
  let _ := z.bd
  exact z.X.hasDimensionLT_of_finite⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.fin
  let _ := z.bd
  exact fun _ => inferInstance⟩

end GapUnblockJB1609.Proofs
