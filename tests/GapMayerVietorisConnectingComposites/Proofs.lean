import GapMayerVietorisConnectingComposites.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMayerVietorisConnectingComposites.Proofs
open GapMayerVietorisConnectingComposites Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.w
  let := S.h
  let := S.e
  exact ⟨S.M.fromBiprod_δ S.F S.n (S.n + 1) rfl, S.M.δ_toBiprod S.F S.n (S.n + 1) rfl⟩⟩

end GapMayerVietorisConnectingComposites.Proofs
