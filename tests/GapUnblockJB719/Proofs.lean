import GapUnblockJB719.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB719.Proofs
open GapUnblockJB719 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ z
  exact Module.Basis.ofSplitExact_apply z.hs z.hfg z.hg z.v z.ha z.hsa z.hlib z.hab⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact z.b.addSubgroupOfClosure_repr_apply z.G z.h z.x z.i⟩

end GapUnblockJB719.Proofs
