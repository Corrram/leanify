import GapUnblockJB508.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB508.Proofs
open GapUnblockJB508 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  exact ((MeasureTheory.tendstoInMeasure_iff_tendsto_Lp p.hp p.fin p.lp p.lg).mpr p.conv).1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  exact ((MeasureTheory.tendstoInMeasure_iff_tendsto_Lp p.hp p.fin p.lp p.lg).mpr p.conv).2.1⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ p
  exact ((MeasureTheory.tendstoInMeasure_iff_tendsto_Lp p.hp p.fin p.lp p.lg).mpr p.conv).2.2⟩

end GapUnblockJB508.Proofs
