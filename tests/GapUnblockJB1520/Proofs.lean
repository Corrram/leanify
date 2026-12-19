import GapUnblockJB1520.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1520.Proofs
open GapUnblockJB1520 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.ga
  let _ := z.gt
  let _ := z.lc
  exact (OpenNormalAddSubgroup.pathComponentZero E).isOpen⟩

end GapUnblockJB1520.Proofs
