import GapIndexedShapes.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapIndexedShapes.Proofs
open GapIndexedShapes Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C A
  rcases A with ⟨X,Y,f⟩
  intro h
  change X = Y at h
  subst Y
  cases X <;> cases f <;> rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C A
  rcases A with ⟨X,Y,f⟩
  intro h
  change X = Y at h
  subst Y
  cases X <;> cases f <;> rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C A
  rcases A with ⟨X,Y,f⟩
  intro h
  change X = Y at h
  subst Y
  cases X <;> cases f <;> rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C A
  rcases A with ⟨X,Y,f⟩
  intro h
  change X = Y at h
  subst Y
  cases X <;> cases f <;> rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C c i A X h
  exact CategoryTheory.IsFiltered.filteredClosure.base (f := fun a : A => a.val) ⟨X,h⟩⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C c i A X h
  exact CategoryTheory.IsCofiltered.cofilteredClosure.base (f := fun a : A => a.val) ⟨X,h⟩⟩

end GapIndexedShapes.Proofs
