import GapUnblockJB1456.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1456.Proofs
open GapUnblockJB1456 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.dec
  exact PairReduction.card_le_logSizeRadius_le_pow_logSizeRadius (t := z.h.choose) (V := z.J) (c := z.c) z.ha⟩

end GapUnblockJB1456.Proofs
