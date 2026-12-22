import GapPointwisePairs.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPointwisePairs.Proofs
open GapPointwisePairs Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c F G
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c F G
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A
  exact ⟨CategoryTheory.FunctorToTypes.binaryProductLimit A.1 A.2⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C hC A
  exact ⟨CategoryTheory.FunctorToTypes.binaryCoproductColimit A.1 A.2⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C hC A
  exact ⟨rfl,rfl⟩⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C hC A
  exact ⟨rfl,rfl⟩⟩

end GapPointwisePairs.Proofs
