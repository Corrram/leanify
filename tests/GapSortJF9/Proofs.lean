import GapSortJF9.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF9.Proofs
open GapSortJF9 Leanify.Types CategoryTheory

/- generates -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; exact h.toGrothendieck_eq⟩
/- localsite -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ J h; have := h; exact ⟨_, ⟨CategoryTheory.Limits.terminalIsTerminal (C := C)⟩⟩⟩

end GapSortJF9.Proofs
