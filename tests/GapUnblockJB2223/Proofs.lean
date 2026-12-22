import GapUnblockJB2223.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2223.Proofs
open GapUnblockJB2223 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact (@ZFSet.Definable.mk_out z.n z.f z.d (z.a z.x)).trans ((congrArg z.f (funext z.h)).trans (@ZFSet.Definable.mk_out z.n z.f z.d (z.b z.x)).symm)⟩

end GapUnblockJB2223.Proofs
