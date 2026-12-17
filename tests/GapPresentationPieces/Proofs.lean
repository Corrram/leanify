import GapPresentationPieces.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPresentationPieces.Proofs
open GapPresentationPieces Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i f h
  exact f.2.2.2.w⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i A
  exact ⟨A.2.2.2⟩⟩

end GapPresentationPieces.Proofs
