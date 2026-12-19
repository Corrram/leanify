import GapUnblockJB1705.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1705.Proofs
open GapUnblockJB1705 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact inf_comm _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact le_trans inf_le_left (SSet.prodStdSimplex₁.ofSimplex_le_filtration le_rfl)⟩

end GapUnblockJB1705.Proofs
