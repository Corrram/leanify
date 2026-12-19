import GapUnblockJB1057.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1057.Proofs
open GapUnblockJB1057 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact z.D.toSheafedSpaceGlueData.ι_isoPresheafedSpace_inv z.j⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact ⟨z.D.toSheafedSpaceGlueData.vPullbackConeIsLimit z.i z.j⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact ⟨z.D.toSheafedSpaceGlueData.toPresheafedSpaceGlueData.vPullbackConeIsLimit z.i z.j⟩⟩

end GapUnblockJB1057.Proofs
