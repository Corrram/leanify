import GapUnblockJB406.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB406.Proofs
open GapUnblockJB406 Leanify.Types

attribute [local instance] JBMulHaarExtOf.grpA JBMulHaarExtOf.topA JBMulHaarExtOf.tgA JBMulHaarExtOf.measA JBMulHaarExtOf.borelA JBMulHaarExtOf.grpB JBMulHaarExtOf.topB JBMulHaarExtOf.tgB JBMulHaarExtOf.measB JBMulHaarExtOf.borelB JBMulHaarExtOf.grpC JBMulHaarExtOf.topC JBMulHaarExtOf.tgC JBMulHaarExtOf.measC JBMulHaarExtOf.borelC JBMulHaarExtOf.lc JBMulHaarExtOf.sep JBMulHaarExtOf.ha JBMulHaarExtOf.hc
attribute [local instance] JBAddHaarExtOf.grpA JBAddHaarExtOf.topA JBAddHaarExtOf.tgA JBAddHaarExtOf.measA JBAddHaarExtOf.borelA JBAddHaarExtOf.grpB JBAddHaarExtOf.topB JBAddHaarExtOf.tgB JBAddHaarExtOf.measB JBAddHaarExtOf.borelB JBAddHaarExtOf.grpC JBAddHaarExtOf.topC JBAddHaarExtOf.tgC JBAddHaarExtOf.measC JBAddHaarExtOf.borelC JBAddHaarExtOf.lc JBAddHaarExtOf.sep JBAddHaarExtOf.ha JBAddHaarExtOf.hc
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact TopologicalGroup.IsSES.inducedMeasure_regular p.ses p.μ p.ν⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact TopologicalGroup.IsSES.isHaarMeasure_inducedMeasure p.ses p.μ p.ν⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact TopologicalGroup.IsSES.pushforward_apply_apply p.1.ses p.1.μ p.2 1⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro p
  exact TopologicalGroup.IsSES.integral_inducedMeasure p.1.ses p.1.μ p.1.ν p.2⟩

end GapUnblockJB406.Proofs
