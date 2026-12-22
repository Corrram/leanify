import GapUnblockJB1591.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1591.Proofs
open GapUnblockJB1591 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact SSet.π₀.sound ((TopCat.toSSetObjEdgeEquiv (X := TopCat.of E) (x := z.x) (y := z.y)).symm z.p)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact (TopCat.zerothHomotopyEquiv (X := TopCat.of E)).symm_apply_apply _⟩

end GapUnblockJB1591.Proofs
