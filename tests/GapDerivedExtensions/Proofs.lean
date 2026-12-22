import GapDerivedExtensions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDerivedExtensions.Proofs
open GapDerivedExtensions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h
  obtain ⟨hl, hd⟩ := h
  exact hd.isLeftKanExtension⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h
  obtain ⟨hl, hd⟩ := h
  exact hd.isRightKanExtension⟩

end GapDerivedExtensions.Proofs
