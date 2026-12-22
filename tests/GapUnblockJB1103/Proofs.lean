import GapUnblockJB1103.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1103.Proofs
open GapUnblockJB1103 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact ClosedSubmodule.mem_mapEquiv_iff z.e z.S z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact ClosedSubmodule.mapEquiv_inf_eq z.e⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  exact ClosedSubmodule.closure_map_eq_mapEquiv_closure z.e z.U⟩

end GapUnblockJB1103.Proofs
