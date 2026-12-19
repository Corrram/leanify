import GapUnblockJB1630.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1630.Proofs
open GapUnblockJB1630 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.disc
  exact ((TopCat.toSSetIsoConst (TopCat.of E)).app z.n).toEquiv.apply_symm_apply z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.disc
  exact ((TopCat.toSSetIsoConst (TopCat.of E)).app z.n).toEquiv.symm_apply_apply z.s⟩

end GapUnblockJB1630.Proofs
