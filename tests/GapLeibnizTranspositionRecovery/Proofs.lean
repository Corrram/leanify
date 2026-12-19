import GapLeibnizTranspositionRecovery.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLeibnizTranspositionRecovery.Proofs
open GapLeibnizTranspositionRecovery Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  let := S.p
  let := S.q
  exact ((CategoryTheory.Functor.LeibnizAdjunction.adj S.F S.G S.u S.X).homEquiv S.Y S.Z).symm_apply_apply S.f⟩

end GapLeibnizTranspositionRecovery.Proofs
