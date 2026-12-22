import GapSiteModules.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSiteModules.Proofs
open GapSiteModules Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0
  intros
  assumption, by
  unfold claim0
  intro C _ R S α M hM P hP
  rw [hP]
  obtain ⟨S', M'⟩ := M
  change S' = S at hM
  subst S
  rw [dite_eq_left rfl]
  rfl⟩

end GapSiteModules.Proofs
