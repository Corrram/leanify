import GapOverlapPullbacks.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapOverlapPullbacks.Proofs
open GapOverlapPullbacks Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  exact congrArg (fun h => (⟨A.F, A.Y, _, _, h⟩ : JFDSQArrowOf C)) (CategoryTheory.Pseudofunctor.DescentData'.pullHom'_eq_pullHom (F := A.F) (sq := A.sq) (obj := A.L) (obj' := A.R) (i₁ := A.i) (i₂ := A.j) A.h A.q A.u A.v A.p A.hu A.hv A.hp A.hk)⟩

end GapOverlapPullbacks.Proofs
