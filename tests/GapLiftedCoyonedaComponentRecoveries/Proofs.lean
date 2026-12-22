import GapLiftedCoyonedaComponentRecoveries.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLiftedCoyonedaComponentRecoveries.Proofs
open GapLiftedCoyonedaComponentRecoveries Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  exact fun x => ConcreteCategory.congr_hom (((uliftCoyonedaRightOpCompCoyoneda.{1} (C := C)).app S.X).app S.P).hom_inv_id x⟩

end GapLiftedCoyonedaComponentRecoveries.Proofs
