import GapUnblockJB698.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB698.Proofs
open GapUnblockJB698 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.cryst
  let _ := z.red
  let _ := z.irr
  exact z.P.isG2_iff⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.cryst
  let _ := z.red
  let _ := z.irr
  exact z.P.isNotG2_iff⟩

end GapUnblockJB698.Proofs
