import GapSheafCoyonedaRestriction.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSheafCoyonedaRestriction.Proofs
open GapSheafCoyonedaRestriction Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  exact ((CategoryTheory.sheafToPresheafCompCoyonedaCompWhiskeringLeftSheafToPresheaf (J := S.J) (A := S.A)).app (Opposite.op S.X)).hom_inv_id_app S.Y⟩

end GapSheafCoyonedaRestriction.Proofs
