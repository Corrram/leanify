import GapUnblockJB1209.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1209.Proofs
open GapUnblockJB1209 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact ⟨fun h => Subtype.ext h, fun h => congrArg (fun v : MeasureTheory.Lp.simpleFunc ℝ 2 z.μ ↦ v.val) h⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  exact MeasureTheory.Lp.simpleFunc.denseRange_coeSimpleFuncNonnegToLpNonneg 2 z.μ ℝ (by norm_num)⟩

end GapUnblockJB1209.Proofs
