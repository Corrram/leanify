import GapStrongComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapStrongComparisons.Proofs
open GapStrongComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i A h
  let _ := A.2.toMonoidal
  exact inferInstanceAs (IsIso (Functor.LaxMonoidal.ε A.1))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i A h
  let _ := A.2.toMonoidal
  exact inferInstanceAs (IsIso (Functor.OplaxMonoidal.η A.1))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i A h X Y
  let _ := A.2.toMonoidal
  exact inferInstanceAs (IsIso (Functor.LaxMonoidal.μ A.1 X Y))⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  rename_i A h X Y
  let _ := A.2.toMonoidal
  exact inferInstanceAs (IsIso (Functor.OplaxMonoidal.δ A.1 X Y))⟩

end GapStrongComparisons.Proofs
