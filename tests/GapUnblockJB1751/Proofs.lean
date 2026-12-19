import GapUnblockJB1751.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1751.Proofs
open GapUnblockJB1751 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.h
  exact RootPairing.EmbeddedG2.threeShortAddLongRoot_eq z.P⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.h
  exact RootPairing.EmbeddedG2.threeShortAddTwoLongRoot_eq z.P⟩

end GapUnblockJB1751.Proofs
