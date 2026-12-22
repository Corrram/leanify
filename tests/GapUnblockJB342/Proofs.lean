import GapUnblockJB342.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB342.Proofs
open GapUnblockJB342 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro f
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro f
  exact f.integrable⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro a f h
  rw [← h]
  exact MeasureTheory.integral_neg (μ := MeasureTheory.volume) (fun x => f x)⟩

end GapUnblockJB342.Proofs
