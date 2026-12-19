import GapBinaryFactorFunctors.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBinaryFactorFunctors.Proofs
open GapBinaryFactorFunctors Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h X Y F e
  obtain ⟨e⟩ := e
  exact ⟨e.app Y⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h X Y F e
  obtain ⟨e⟩ := e
  exact ⟨e.app Y⟩⟩

end GapBinaryFactorFunctors.Proofs
