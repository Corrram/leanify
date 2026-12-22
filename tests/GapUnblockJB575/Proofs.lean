import GapUnblockJB575.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB575.Proofs
open GapUnblockJB575 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  exact (Finsupp.supportedEquivFinsupp (M := E) (R := ℝ) p.s).symm_apply_apply p.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  exact (Finsupp.congr (M := E) (R := ℝ) p.s p.t p.e).symm_apply_apply p.f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ p
  exact (Finsupp.supportedEquivFinsupp (M := E) (R := ℝ) p.t).symm_apply_apply _⟩

end GapUnblockJB575.Proofs
