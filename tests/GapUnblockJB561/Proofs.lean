import GapUnblockJB561.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB561.Proofs
open GapUnblockJB561 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  let _ := p.idx
  exact congrFun (coe_basisOfTopLeSpanOfCardEqFinrank p.b p.span p.card) p.i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  let _ := p.idx
  exact linearIndependent_of_top_le_span_of_card_eq_finrank p.span p.card⟩

end GapUnblockJB561.Proofs
