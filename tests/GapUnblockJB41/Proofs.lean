import GapUnblockJB41.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB41.Proofs
open GapUnblockJB41 Leanify.Types

theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; simp_all, by
  unfold claim0; intros
  rename_i hx
  exact ⟨hx.1, hx.2.mono fun _ ha => (by solve_by_elim)⟩⟩

end GapUnblockJB41.Proofs
