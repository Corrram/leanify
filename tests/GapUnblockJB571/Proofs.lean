import GapUnblockJB571.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB571.Proofs
open GapUnblockJB571 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  classical
  exact DFinsupp.coprodMap_apply_single (fun i => (p.V i).subtype) p.i p.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  classical
  exact p.ind.linearEquiv_symm_apply p.span p.x.property⟩

end GapUnblockJB571.Proofs
