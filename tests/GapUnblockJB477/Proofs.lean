import GapUnblockJB477.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB477.Proofs
open GapUnblockJB477 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ _ p
  exact LinearMap.extendOfNorm_eq p.dense ⟨p.C,p.bound⟩ p.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ _ p
  exact LinearMap.norm_extendOfNorm_apply_le p.dense p.C p.bound⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ _ p
  exact p.f.extendOfIsometry_eq p.dense p.norm p.x⟩

end GapUnblockJB477.Proofs
