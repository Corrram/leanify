import GapCuratedQT11.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCuratedQT11.Proofs
open GapCuratedQT11 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; rename_i h _; rw [show _ = fun _ => _ from funext h]; exact uniformContinuous_const, by
  unfold claim0; intros; rename_i h; rw [h]; exact QTCompletionOf.equiv.symm.continuous.comp (UniformSpace.Completion.continuous_map.comp QTCompletionOf.equiv.continuous)⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i X _ B _ _; exact (QTStoneCechOf.equiv (X := X) (B := B)).symm.compactSpace⟩

end GapCuratedQT11.Proofs
