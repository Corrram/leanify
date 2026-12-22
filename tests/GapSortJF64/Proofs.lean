import GapSortJF64.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF64.Proofs
open GapSortJF64 Leanify.Types CategoryTheory AlgebraicGeometry

/- freeaddcommmon -/
unseal Leanify.Types.JFSetCatOf in
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; exact (AddCommMonCat.adj).leftAdjoint_preservesColimits⟩
/- freeab -/
unseal Leanify.Types.JFSetCatOf in
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; exact (AddCommGrpCat.adj).leftAdjoint_preservesColimits⟩
/- freecommring -/
unseal Leanify.Types.JFSetCatOf in
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; exact (CommRingCat.adj).leftAdjoint_preservesColimits⟩

end GapSortJF64.Proofs
