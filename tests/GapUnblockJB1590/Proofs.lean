import GapUnblockJB1590.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1590.Proofs
open GapUnblockJB1590 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  rw [Equiv.apply_symm_apply]
  exact z.p.hom₀⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact (TopCat.toSSetObjEdgeEquiv (X := TopCat.of E) (x := z.x) (y := z.y)).apply_symm_apply _⟩

end GapUnblockJB1590.Proofs
