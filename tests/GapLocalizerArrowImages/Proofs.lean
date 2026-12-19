import GapLocalizerArrowImages.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocalizerArrowImages.Proofs
open GapLocalizerArrowImages Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.src
  let _ := A.tgt
  intro f h
  exact (congrArg (A.u.homMap A.L A.M) h).trans (A.u.homMap_map A.L A.M f)⟩

end GapLocalizerArrowImages.Proofs
