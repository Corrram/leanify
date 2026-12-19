import GapUnblockJB916.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB916.Proofs
open GapUnblockJB916 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.w (TopCat.stalkToFiber_germ _ _ _ _ z.s)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact z.s.2.1⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact congrFun z.s.2.2 ⟨z.x, z.hx⟩⟩

end GapUnblockJB916.Proofs
