import GapUnblockJB453.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB453.Proofs
open GapUnblockJB453 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  apply congrArg (Nat.cast : ℕ → ℝ)
  simpa using
    FormalMultilinearSeries.compChangeOfVariables_sum p.m p.M p.N (fun _ => (1 : ℕ)) (fun _ => 1) (fun _ _ => rfl)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  apply congrArg (Nat.cast : ℕ → ℝ)
  exact FormalMultilinearSeries.compChangeOfVariables_length _ _ _ p.valid⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact FormalMultilinearSeries.mem_compPartialSumTarget_iff.mpr p.valid⟩

end GapUnblockJB453.Proofs
