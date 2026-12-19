import GapUnblockJB1809.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1809.Proofs
open GapUnblockJB1809 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.c
  exact PresheafOfModulesOfCommRing.Derivation'.d_app (PresheafOfModulesOfCommRing.Derivation'.mk (M := z.M) (φ' := z.φ) z.d z.compat) z.a⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.c
  exact (PresheafOfModulesOfCommRing.Derivation'.mk (M := z.M) (φ' := z.φ) z.d z.compat).d_mul _ _⟩

end GapUnblockJB1809.Proofs
