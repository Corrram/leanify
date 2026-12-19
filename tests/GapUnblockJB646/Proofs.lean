import GapUnblockJB646.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB646.Proofs
open GapUnblockJB646 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.sb
  let _ := z.ne
  let _ := z.pr
  exact ⟨(z.hx.prodMk z.hy).aemeasurable, (ProbabilityTheory.compProd_map_condDistrib z.hx.aemeasurable z.hy.aemeasurable).symm⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.sb
  let _ := z.ne
  let _ := z.pr
  change ProbabilityTheory.IsMarkovKernel (ProbabilityTheory.condDistrib z.Y z.X z.P)
  infer_instance⟩

end GapUnblockJB646.Proofs
