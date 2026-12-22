import GapUnblockJB472.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB472.Proofs
open GapUnblockJB472 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ p
  exact congrArg (fun x => (⟨p.n,p.X,p.b,x⟩ : JBOrderedEndOf R)) ((algEquivMatrix p.b).symm_apply_apply p.f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ p
  exact congrArg (fun x => (⟨p.n,p.X,p.b,x⟩ : JBOrderedMatrixOf R)) ((algEquivMatrix p.b).apply_symm_apply p.a)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ p
  exact (Matrix.toLinOfInv (Pi.basisFun R (Fin p.n)) (Pi.basisFun R (Fin p.m)) p.ab p.ba).bijective⟩

end GapUnblockJB472.Proofs
