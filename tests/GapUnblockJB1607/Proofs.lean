import GapUnblockJB1607.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1607.Proofs
open GapUnblockJB1607 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact (SSet.stdSimplex.sdIso.{0}.app z.n).inv_hom_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact SSet.stdSimplex.sdIso.hom.naturality z.f⟩

end GapUnblockJB1607.Proofs
