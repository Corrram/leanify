import GapUnblockJB108.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB108.Proofs
open GapUnblockJB108 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X A rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X A _ i _
  exact inferInstanceAs (AlgebraicGeometry.IsAffine (AlgebraicGeometry.Spec (i.1.2.X i.2)))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X p _
  exact p.2.2.2.2.2.hx.trans p.2.2.2.2.2.hy.symm⟩

end GapUnblockJB108.Proofs
