import GapFactorActions.Article

namespace GapFactorActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ D p _ q _ a _ h
  rw [h.1]
  exact h.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro e f U h
  rw [h.1]
  exact h.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ A _ _ g a
  change algebraMap g.2.Ring A (g.2.σ a) = a
  rw [g.2.algebraMap_eq]
  exact g.2.aeval_val_σ a⟩

end GapFactorActions.Proofs
