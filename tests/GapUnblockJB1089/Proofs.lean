import GapUnblockJB1089.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1089.Proofs
open GapUnblockJB1089 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (z.U.sheafOfModulesEquivOverInverseUnit z.R).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact ((z.U.sheafOfModulesEquivOver z.R).unitIso.app z.M).hom_inv_id⟩

end GapUnblockJB1089.Proofs
