import GapUnblockJB555.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB555.Proofs
open GapUnblockJB555 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  exact p.hs.coeff_apply_of_mem p.hx p.t p.i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  exact p.hs.toBasisAt_coe p.hx p.i⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ p
  exact p.hs.coeff_sum_eq p.t p.hx⟩

end GapUnblockJB555.Proofs
