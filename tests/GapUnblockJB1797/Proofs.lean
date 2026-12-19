import GapUnblockJB1797.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1797.Proofs
open GapUnblockJB1797 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.r
  let _ := z.h
  exact (Alexandrov.isLimit z.F z.I z.U).fac _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.r
  let _ := z.h
  exact fun _ _ h => (Alexandrov.isLimit z.F z.I z.U).hom_ext h⟩

end GapUnblockJB1797.Proofs
