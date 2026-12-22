import GapInternalRelations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapInternalRelations.Proofs
open GapInternalRelations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i R
  exact ⟨R.2.2.2.2.r,R.2.2.2.2.reflexivity₁,R.2.2.2.2.reflexivity₂⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i R
  exact R.2.2.2.2.isKernelPair⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i A
  exact A.fac⟩

end GapInternalRelations.Proofs
