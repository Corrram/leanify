import GapFreeTensorWords.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFreeTensorWords.Proofs
open GapFreeTensorWords Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i f w h
  rw [h]
  exact FreeMonoidalCategory.normalizeObj_congr .unit (X := f.1) (Y := f.2.1) (Quot.mk _ f.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i X
  exact ⟨X.2,rfl⟩⟩

end GapFreeTensorWords.Proofs
