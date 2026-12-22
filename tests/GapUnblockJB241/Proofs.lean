import GapUnblockJB241.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB241.Proofs
open GapUnblockJB241 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro f
  let := f.cat
  let := f.simplicial
  exact congrArg (fun x => (⟨f.C,f.X,f.Y,x⟩ : JBSimplicialHomOf)) ((CategoryTheory.SimplicialCategory.homEquiv' f.X f.Y).symm_apply_apply f.f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro x
  let := x.cat
  let := x.simplicial
  exact congrArg (fun y => (⟨x.C,x.X,x.Y,y⟩ : JBSimplicialVertexOf)) ((CategoryTheory.SimplicialCategory.homEquiv' x.X x.Y).apply_symm_apply x.x)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro e
  let := e.cat
  let := e.free
  exact @CategoryTheory.IsIso.of_groupoid e.G e.cat _ _ (IsFreeGroupoid.of e.e)⟩

end GapUnblockJB241.Proofs
