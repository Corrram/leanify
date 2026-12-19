import GapUnblockJB598.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB598.Proofs
open GapUnblockJB598 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.val.mt
  let _ := z.val.me
  exact ProbabilityTheory.IsAEKolmogorovProcess.IsKolmogorovProcess_mk z.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.val.mt
  let _ := z.val.me
  exact ProbabilityTheory.IsAEKolmogorovProcess.ae_eq_mk z.property⟩

end GapUnblockJB598.Proofs
