import GapUnblockJB1799.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1799.Proofs
open GapUnblockJB1799 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact (z.D.toSheafedSpaceGlueData.vPullbackConeIsLimit z.i z.j).lift_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (z.D.toSheafedSpaceGlueData.toPresheafedSpaceGlueData.vPullbackConeIsLimit z.i z.j).lift_self⟩

end GapUnblockJB1799.Proofs
