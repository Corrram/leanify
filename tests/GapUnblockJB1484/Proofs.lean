import GapUnblockJB1484.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1484.Proofs
open GapUnblockJB1484 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.dec
  exact Function.locallyFinsuppWithin.single_apply.trans (ite_eq_left rfl)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.dec
  exact Function.locallyFinsuppWithin.single_apply.trans (ite_eq_right z.h)⟩

end GapUnblockJB1484.Proofs
