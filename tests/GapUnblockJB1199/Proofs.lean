import GapUnblockJB1199.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1199.Proofs
open GapUnblockJB1199 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  let _ := z.h
  exact (PolishSpace.measurableEquivNatBoolOfNotCountable z.large).symm.measurable⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  let _ := z.h
  exact MeasurableSpace.measurable_mapNatBool X⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  let _ := z.h
  exact (MeasurableSpace.injective_mapNatBool X).eq_iff⟩

end GapUnblockJB1199.Proofs
