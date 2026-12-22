import GapUnblockJB59.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB59.Proofs
open GapUnblockJB59 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro C _ X P U _ K ⟨rfl, h⟩
  exact CategoryTheory.PreZeroHypercover.presieve₀_mem_precoverage_iff.mpr h⟩

end GapUnblockJB59.Proofs
