import GapExactFunctors.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapExactFunctors.Proofs
open GapExactFunctors Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i F G h
  subst G
  exact F.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i F G h
  subst G
  exact F.property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i F G h
  subst G
  exact F.property⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  subst_vars
  rfl⟩

end GapExactFunctors.Proofs
