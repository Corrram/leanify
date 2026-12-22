import GapUnblockJB645.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB645.Proofs
open GapUnblockJB645 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.cnt
  let _ := z.sf
  let _ := z.mh
  let _ := z.hh
  exact ProbabilityTheory.Kernel.condKernelCountable.instIsCondKernel z.η z.atom z.κ⟩

end GapUnblockJB645.Proofs
