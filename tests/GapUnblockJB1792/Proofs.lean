import GapUnblockJB1792.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1792.Proofs
open GapUnblockJB1792 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.v ((TopCat.Sheaf.isTerminalOfEmpty z.F).hom_ext _ _)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (TopCat.Sheaf.isTerminalOfEqEmpty z.F z.h).hom_ext _ _⟩

end GapUnblockJB1792.Proofs
