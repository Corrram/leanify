import GapUnblockJB338.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB338.Proofs
open GapUnblockJB338 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro d h
  let : ProbabilityTheory.IsMarkovKernel d.1.2.2 := h
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro d h
  let : ProbabilityTheory.IsMarkovKernel d.1.2.2 := h
  infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro r
  apply congrArg (fun k => (⟨r.X,r.Z,k⟩ : JBKernelArrowOf))
  ext a s hs
  rw [ProbabilityTheory.Kernel.comapRight_apply,ProbabilityTheory.Kernel.map_apply _ r.e.measurable,r.e.comap_symm]⟩

end GapUnblockJB338.Proofs
