import GapUnblockJB1348.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1348.Proofs
open GapUnblockJB1348 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.fa
  let _ := z.fb
  let _ := z.da
  let _ := z.db
  exact congrArg z.f (AlternatingMap.domCoprod.summand_add_swap_smul_eq_zero z.a z.b z.σ z.h z.hij)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.fa
  let _ := z.fb
  let _ := z.da
  let _ := z.db
  exact AlternatingMap.domCoprod.summand_add_swap_smul_eq_zero z.a z.b z.σ z.h z.hij⟩

end GapUnblockJB1348.Proofs
