import GapUnblockJB40.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB40.Proofs
open GapUnblockJB40 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros
  rename_i h
  obtain ⟨T, rfl, _⟩ := h
  simpa only [T.source_eq] using T.open_source⟩

end GapUnblockJB40.Proofs
