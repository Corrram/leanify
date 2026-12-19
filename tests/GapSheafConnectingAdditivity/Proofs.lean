import GapSheafConnectingAdditivity.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSheafConnectingAdditivity.Proofs
open GapSheafConnectingAdditivity Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  exact map_add (CategoryTheory.Sheaf.H.δ S.h S.n (S.n + 1) rfl) S.x S.y⟩

end GapSheafConnectingAdditivity.Proofs
