import GapUnblockJB562.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB562.Proofs
open GapUnblockJB562 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  simp [finsetBasisOfTopLeSpanOfCardEqFinrank]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  simp [setBasisOfTopLeSpanOfCardEqFinrank]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  let q := JBFullIndexedOf K p
  let _ := q.idx
  exact linearIndependent_of_top_le_span_of_card_eq_finrank q.span q.card⟩

end GapUnblockJB562.Proofs
