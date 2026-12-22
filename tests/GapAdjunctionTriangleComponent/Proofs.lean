import GapAdjunctionTriangleComponent.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAdjunctionTriangleComponent.Proofs
open GapAdjunctionTriangleComponent Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.d
  have h := NatTrans.congr_app S.t.right_triangle S.Y
  change S.t.unit.app (S.G.obj S.Y) ≫ 𝟙 _ ≫ S.G.map (S.t.counit.app S.Y) = 𝟙 _ at h
  rw [Category.id_comp] at h
  exact h⟩

end GapAdjunctionTriangleComponent.Proofs
