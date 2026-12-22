import GapAdjoinedArrows.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAdjoinedArrows.Proofs
open GapAdjoinedArrows Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C inst f
  rcases f with ⟨X,Y,f⟩
  change Y = WithInitial.star → X = WithInitial.star
  rintro rfl
  cases X <;> first | rfl | exact PEmpty.elim f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C inst f
  rcases f with ⟨X,Y,f⟩
  change X = WithTerminal.star → Y = WithTerminal.star
  rintro rfl
  cases Y <;> first | rfl | exact PEmpty.elim f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C inst f
  rcases f with ⟨D,X,Y,f⟩
  change ¬ ∃ (x : D) (y : C), X = Join.right x ∧ Y = Join.left y
  rintro ⟨x,y,rfl,rfl⟩
  exact PEmpty.elim f⟩

end GapAdjoinedArrows.Proofs
