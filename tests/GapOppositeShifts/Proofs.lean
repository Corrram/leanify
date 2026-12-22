import GapOppositeShifts.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapOppositeShifts.Proofs
open GapOppositeShifts Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let _ := S.1
  show IsIso (((Pretriangulated.shiftFunctorOpIso C S.2.1 (-S.2.1) (add_neg_cancel _)).hom.app (Opposite.op S.2.2)).unop)
  infer_instance⟩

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
  intros
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intros
  rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intros
  rfl⟩

end GapOppositeShifts.Proofs
