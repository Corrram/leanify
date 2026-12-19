import GapTransposedCones.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTransposedCones.Proofs
open GapTransposedCones Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A h
  exact ⟨CategoryTheory.Limits.isColimitCoconeRightOpOfCone A.2.1 h.some⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A h
  exact ⟨CategoryTheory.Limits.isLimitConeRightOpOfCocone A.2.1 h.some⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c A h
  exact ⟨CategoryTheory.Limits.isColimitCoconeLeftOpOfCone A.2.1 h.some⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c A h
  exact ⟨CategoryTheory.Limits.isLimitConeLeftOpOfCocone A.2.1 h.some⟩⟩

end GapTransposedCones.Proofs
