import GapUnblockJB168.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB168.Proofs
open GapUnblockJB168 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro P
  let := P.inc
  exact fun _ _ h => ⟨P.plane.mkLine h, P.plane.mkLine_ax h⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro P
  let := P.inc
  exact fun _ _ h => ⟨P.plane.mkPoint h, P.plane.mkPoint_ax h⟩⟩

end GapUnblockJB168.Proofs
