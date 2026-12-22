import GapObjectFamilyRefinements.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapObjectFamilyRefinements.Proofs
open GapObjectFamilyRefinements Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S h Z i j f g
  change S.G.map f.op (S.a.app _ (S.x i)) = S.G.map g.op (S.a.app _ (S.x j))
  rw [← CategoryTheory.NatTrans.naturality_apply, ← CategoryTheory.NatTrans.naturality_apply, h Z i j f g]⟩

end GapObjectFamilyRefinements.Proofs
