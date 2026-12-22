import GapUnblockJB203.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB203.Proofs
open GapUnblockJB203 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro v
  let := v.top
  let := v.charts
  let := v.grp
  exact addInvariantVectorField_add v.v v.v⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro v
  let := v.ring
  let := v.src
  let := v.tgt
  let := v.add
  let := v.scal
  exact DFunLike.congr_fun (map_one (Representation.ind v.e v.r)) v.v⟩

end GapUnblockJB203.Proofs
