import GapUnblockJB1507.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1507.Proofs
open GapUnblockJB1507 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.R.topology
  let B := ModuleFilterBasis.ofBases z.R z.M z.s z.l z.r
  exact B.smul_left z.x z.h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.R.topology
  let B := ModuleFilterBasis.ofBases z.R z.M z.s z.l z.r
  exact B.smul z.h⟩

end GapUnblockJB1507.Proofs
