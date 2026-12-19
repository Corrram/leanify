import GapVerticalSquarePaths.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapVerticalSquarePaths.Proofs
open GapVerticalSquarePaths Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  change 𝟙 _ ≫ S.V.map (S.a.natTrans.app S.X) ≫ 𝟙 _ ≫ S.b.natTrans.app (S.L.obj S.X) ≫ 𝟙 _ = S.V.map (S.a.natTrans.app S.X) ≫ S.b.natTrans.app (S.L.obj S.X)
  simp⟩

end GapVerticalSquarePaths.Proofs
