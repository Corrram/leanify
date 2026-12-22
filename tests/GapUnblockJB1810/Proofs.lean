import GapUnblockJB1810.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1810.Proofs
open GapUnblockJB1810 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.c
  exact congrArg z.v ((PresheafOfModulesOfCommRing.Derivation'.Universal.mk (d := z.d) z.desc z.fac z.unique).postcomp_injective _ _ ((PresheafOfModulesOfCommRing.Derivation'.Universal.mk (d := z.d) z.desc z.fac z.unique).fac (z.d.postcomp z.f)))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.c
  exact (PresheafOfModulesOfCommRing.Derivation'.Universal.mk (d := z.d) z.desc z.fac z.unique).postcomp_injective _ _ ((PresheafOfModulesOfCommRing.Derivation'.Universal.mk (d := z.d) z.desc z.fac z.unique).fac (z.d.postcomp z.f))⟩

end GapUnblockJB1810.Proofs
