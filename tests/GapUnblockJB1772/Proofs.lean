import GapUnblockJB1772.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1772.Proofs
open GapUnblockJB1772 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.v (((MeasurableSpace.giGenerateFrom (α := z.X)).choice_eq _ _).trans ((MeasurableSpace.giGenerateFrom (α := z.X)).l_u_eq z.m))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact ((MeasurableSpace.giGenerateFrom (α := z.X)).choice_eq _ _).trans ((MeasurableSpace.giGenerateFrom (α := z.X)).l_u_eq z.m)⟩

end GapUnblockJB1772.Proofs
