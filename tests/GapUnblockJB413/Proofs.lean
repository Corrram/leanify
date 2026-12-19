import GapUnblockJB413.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB413.Proofs
open GapUnblockJB413 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ p
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ _ p
  exact congrArg (Sigma.mk p.1) ((ContinuousLinearMap.flipMultilinearEquiv ℝ (fun _ : Fin p.1 => E) E E).symm_apply_apply p.2)⟩

end GapUnblockJB413.Proofs
