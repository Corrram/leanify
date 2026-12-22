import GapUnblockJB231.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB231.Proofs
open GapUnblockJB231 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro ⟨a,b,f⟩
  cases f with
  | δ i => exact Or.inl (SimplexCategoryGenRel.faces.δ i)
  | σ i => exact Or.inr (SimplexCategoryGenRel.degeneracies.σ i)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro r
  let q := CategoryTheory.Quotient.functor FreeSimplexQuiver.homRel
  exact congrArg (fun x => (⟨q.obj r.a,q.obj r.b,x⟩ : JBPresentedArrowOf)) (CategoryTheory.Quotient.sound _ r.rel)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro f
  exact (SemiSimplexCategory.homEquiv f.2.2).injective⟩

end GapUnblockJB231.Proofs
