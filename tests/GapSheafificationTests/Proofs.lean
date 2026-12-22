import GapSheafificationTests.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSheafificationTests.Proofs
open GapSheafificationTests Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S h
  let _ := S.left
  let _ := S.right
  let _ : S.J.PreservesSheafification S.F := h
  show IsIso (((presheafToSheafCompComposeAndSheafifyIso S.J S.F).inv.app S.P).hom.app (Opposite.op S.X))
  infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c S
  let _ := S.1.left
  let _ := S.1.right
  let _ := S.2
  show IsIso (((presheafToSheafCompComposeAndSheafifyIso S.1.J S.1.F).hom.app S.1.P).hom.app (Opposite.op S.1.X))
  infer_instance⟩

end GapSheafificationTests.Proofs
