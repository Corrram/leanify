import GapSubgroupoidInclusions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSubgroupoidInclusions.Proofs
open GapSubgroupoidInclusions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  exact CategoryTheory.Subgroupoid.inclusion_inj_on_objects S.2.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  exact CategoryTheory.Subgroupoid.inclusion_faithful S.2.property⟩

end GapSubgroupoidInclusions.Proofs
