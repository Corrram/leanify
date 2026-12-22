import GapFiniteIntervalEnumeration.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFiniteIntervalEnumeration.Proofs
open GapFiniteIntervalEnumeration Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C S
  let := S.p
  exact S.t.finset_mem_Ico S.a S.b S.x⟩

end GapFiniteIntervalEnumeration.Proofs
