import GapRelativePullbacks.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRelativePullbacks.Proofs
open GapRelativePullbacks Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let _ := S.2.1.2.1
  let _ := S.2.1.2.2
  exact Functor.relativelyRepresentable.symmetry_fst S.2.2.2.2.2.1.2 S.2.2.2.2.2.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let _ := S.2.1.2.1
  let _ := S.2.1.2.2
  exact Functor.relativelyRepresentable.symmetry_snd S.2.2.2.2.2.1.2 S.2.2.2.2.2.2.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rfl⟩

end GapRelativePullbacks.Proofs
