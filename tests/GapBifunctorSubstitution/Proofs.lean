import GapBifunctorSubstitution.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBifunctorSubstitution.Proofs
open GapBifunctorSubstitution Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C c S
  exact inferInstanceAs (IsIso (𝟙 (JFBFSLeftValueOf S)))⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C c S
  exact inferInstanceAs (IsIso (𝟙 (JFBFSRightValueOf S)))⟩

end GapBifunctorSubstitution.Proofs
