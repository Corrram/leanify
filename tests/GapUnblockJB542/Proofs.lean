import GapUnblockJB542.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB542.Proofs
open GapUnblockJB542 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  exact (p.f.isometryOfOrthonormal p.hB p.hf).norm_map⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  exact coe_basisOfOrthonormalOfCardEqFinrank p.hv p.hn⟩

end GapUnblockJB542.Proofs
