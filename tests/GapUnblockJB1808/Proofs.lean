import GapUnblockJB1808.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1808.Proofs
open GapUnblockJB1808 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.c
  exact congrArg z.v ((PresheafOfModulesOfCommRing.Derivation'.mk (M := z.M) (φ' := z.φ) z.d z.compat).d_map z.f z.b)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  rfl⟩

end GapUnblockJB1808.Proofs
