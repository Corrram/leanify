import GapUnblockJB376.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB376.Proofs
open GapUnblockJB376 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact Iff.rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact Iff.rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact p.indep.indepFun p.ne⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro p
  exact (p.indep.indepFun p.ne).symm⟩

end GapUnblockJB376.Proofs
