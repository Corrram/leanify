import GapUnblockJB1141.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1141.Proofs
open GapUnblockJB1141 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  let _ := z.discrete
  exact (homeoWithUpperSetTopologyorderIso X).symm_apply_apply z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact (orderIsoSpecializationWithUpperSetTopology (Specialization X)).map_rel_iff⟩

end GapUnblockJB1141.Proofs
