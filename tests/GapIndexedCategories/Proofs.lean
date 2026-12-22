import GapIndexedCategories.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapIndexedCategories.Proofs
open GapIndexedCategories Leanify.Types CategoryTheory

theorem nonemptyFiber {C : Type} [Leanify.Types.SmallCategory C] {F : JFIDGrothendieckBaseOf C}
    (P : JFIDGrothendieckOf C) (h : JFIDGrothendieckForOf F P) :
    JFIDGrothendieckInhabitedOf (JFIDGrothendieckBaseObjectOf P) F := by
  rw [← show P.1 = F from h]
  exact ⟨P.2.fiber⟩
theorem nonemptyContravariantFiber {C : Type} [Leanify.Types.SmallCategory C] {F : JFIDCoGrothendieckBaseOf C}
    (P : JFIDCoGrothendieckOf C) (h : JFIDCoGrothendieckForOf F P) :
    JFIDCoGrothendieckInhabitedOf (JFIDCoGrothendieckBaseObjectOf P) F := by
  rw [← show P.1 = F from h]
  exact ⟨P.2.fiber⟩
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h _ e
  rw [e]
  exact nonemptyFiber _ h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h _ e
  rw [e]
  exact nonemptyContravariantFiber _ h⟩

end GapIndexedCategories.Proofs
