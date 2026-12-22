import GapUnblockJB1383.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1383.Proofs
open GapUnblockJB1383 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.cs
  exact (z.f.nonlinearRightInverseOfSurjective z.h).right_inv _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.cs
  exact (z.f.nonlinearRightInverseOfSurjective z.h).bound _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  let _ := z.cs
  exact z.f.nonlinearRightInverseOfSurjective_nnnorm_pos z.h⟩

end GapUnblockJB1383.Proofs
