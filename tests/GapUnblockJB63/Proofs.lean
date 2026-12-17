import GapUnblockJB63.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB63.Proofs
open GapUnblockJB63 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X F _ R rfl A ⟨i, rfl⟩
  exact R.2.mem_sets.mpr ⟨i, Set.Subset.rfl⟩⟩

end GapUnblockJB63.Proofs
