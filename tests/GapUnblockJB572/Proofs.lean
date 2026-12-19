import GapUnblockJB572.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB572.Proofs
open GapUnblockJB572 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  exact fun j => rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  classical
  exact (DFinsupp.domLCongr (R := ℝ) (M := fun i => ↥(p.V i)) p.e).symm_apply_apply _⟩

end GapUnblockJB572.Proofs
