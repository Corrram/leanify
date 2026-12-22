import GapUnblockJB1243.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1243.Proofs
open GapUnblockJB1243 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ z
  let _ := z.add
  let _ := z.modu
  exact SymmetricPower.range_mk K z.I z.E⟩

end GapUnblockJB1243.Proofs
