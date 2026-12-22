import GapUnblockJB139.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB139.Proofs
open GapUnblockJB139 Leanify.Types
open scoped ComplexOrder

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro v
  exact UniformSpace.Completion.norm_coe v.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro A
  exact A.2.centralizer_centralizer'⟩

end GapUnblockJB139.Proofs
