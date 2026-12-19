import GapUnblockJB1361.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1361.Proofs
open GapUnblockJB1361 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact congrFun z.D.basis_proj z.n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact z.D.basis_proj⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  simpa only [min_self] using z.D.basis.proj_comp z.n z.n z.x⟩

end GapUnblockJB1361.Proofs
