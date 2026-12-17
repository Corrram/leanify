import GapUnblockJB135.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB135.Proofs
open GapUnblockJB135 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ p
  exact p.2.2.le⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact Nat.cast_nonneg p.2.1⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro h
  exact h.2.2.2.2.2.δ_castSucc_map⟩

end GapUnblockJB135.Proofs
