import GapUnblockJB1421.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1421.Proofs
open GapUnblockJB1421 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact map_add (Function.HasTemperateGrowth.toTemperedDistribution MeasureTheory.volume z.h) _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact map_smul (Function.HasTemperateGrowth.toTemperedDistribution MeasureTheory.volume z.h) z.c z.g⟩

end GapUnblockJB1421.Proofs
