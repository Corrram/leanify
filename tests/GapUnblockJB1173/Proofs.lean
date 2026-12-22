import GapUnblockJB1173.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1173.Proofs
open GapUnblockJB1173 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  exact map_mul MeasureTheory.AEEqFun.toGermMonoidHom z.f z.g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact MeasureTheory.AEEqFun.toGerm_injective.eq_iff⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  exact z.f.toGerm_eq⟩

end GapUnblockJB1173.Proofs
