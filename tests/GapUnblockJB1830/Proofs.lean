import GapUnblockJB1830.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1830.Proofs
open GapUnblockJB1830 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.hm
  exact ProbabilityTheory.Kernel.trajContent_cylinder (X := fun i => z.X i) (κ := z.k) z.h z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.hm
  exact ProbabilityTheory.Kernel.trajContent_ne_top (X := fun i => z.X i) (κ := z.k)⟩

end GapUnblockJB1830.Proofs
