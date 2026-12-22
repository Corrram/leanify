import GapUnblockJB1322.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1322.Proofs
open GapUnblockJB1322 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.fd
  exact congrArg Subtype.val ((FiniteDimensional.LinearEquiv.quotEquivOfQuotEquiv z.h).apply_symm_apply z.x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.fd
  exact (FiniteDimensional.LinearEquiv.quotEquivOfEquiv z.f z.e).symm_apply_apply _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  let _ := z.fd
  exact map_zero (FiniteDimensional.LinearEquiv.quotEquivOfQuotEquiv z.h)⟩

end GapUnblockJB1322.Proofs
