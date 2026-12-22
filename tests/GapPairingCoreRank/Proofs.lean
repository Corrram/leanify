import GapPairingCoreRank.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPairingCoreRank.Proofs
open GapPairingCoreRank Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C S
  let := S.o
  exact fun _ _ h => S.t.lt h⟩

end GapPairingCoreRank.Proofs
