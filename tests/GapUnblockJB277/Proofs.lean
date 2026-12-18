import GapUnblockJB277.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB277.Proofs
open GapUnblockJB277 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro @⟨I,B,F,b,f,C,i,j,p,h⟩
  constructor
  · intro v
    exact (C.coordChange_comp j i j p ⟨⟨h.2,h.1⟩,h.2⟩ v).trans (C.coordChange_self j p h.2 v)
  · intro v
    exact (C.coordChange_comp i j i p ⟨h,h.1⟩ v).trans (C.coordChange_self i p h.1 v)⟩

end GapUnblockJB277.Proofs
