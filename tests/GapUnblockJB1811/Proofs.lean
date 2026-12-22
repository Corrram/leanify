import GapUnblockJB1811.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1811.Proofs
open GapUnblockJB1811 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.c
  exact (PresheafOfModulesOfCommRing.Derivation'.Universal.mk (d := z.d) z.desc z.fac z.unique).fac z.e⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.c
  exact fun h => (PresheafOfModulesOfCommRing.Derivation'.Universal.mk (d := z.d) z.desc z.fac z.unique).postcomp_injective _ _ (h.trans ((PresheafOfModulesOfCommRing.Derivation'.Universal.mk (d := z.d) z.desc z.fac z.unique).fac z.e).symm)⟩

end GapUnblockJB1811.Proofs
