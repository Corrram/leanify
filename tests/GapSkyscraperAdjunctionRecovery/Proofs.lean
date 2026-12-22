import GapSkyscraperAdjunctionRecovery.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSkyscraperAdjunctionRecovery.Proofs
open GapSkyscraperAdjunctionRecovery Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.h
  let := S.l
  let := S.b
  exact ((S.p.skyscraperSheafAdjunction (A := S.A)).homEquiv S.P S.X).symm_apply_apply S.g⟩

end GapSkyscraperAdjunctionRecovery.Proofs
