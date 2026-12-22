import GapUnblockJB1357.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1357.Proofs
open GapUnblockJB1357 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.ng
  let _ := z.ns
  let _ := z.cs
  exact z.f.fromCompletion_apply_coe z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.ng
  let _ := z.ns
  let _ := z.cs
  exact z.f.completion_apply_coe z.x⟩

end GapUnblockJB1357.Proofs
