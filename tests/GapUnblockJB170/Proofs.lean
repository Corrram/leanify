import GapUnblockJB170.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB170.Proofs
open GapUnblockJB170 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro U
  let := U.cat
  exact fun _ _ e => U.d.property_trans e⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro U
  let := U.str
  exact fun i => U.d.isOver_map i⟩

end GapUnblockJB170.Proofs
