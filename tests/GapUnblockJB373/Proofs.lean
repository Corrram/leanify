import GapUnblockJB373.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB373.Proofs
open GapUnblockJB373 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ p x
  exact Submodule.smul_mem _ (p.2.2.2.1 x) (Submodule.subset_span (Set.mem_singleton p.2.2.2.2))⟩

end GapUnblockJB373.Proofs
