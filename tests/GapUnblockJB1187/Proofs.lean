import GapUnblockJB1187.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1187.Proofs
open GapUnblockJB1187 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  let _ := z.dec
  exact (MeasurableEquiv.piMeasurableEquivTProd (π := fun _ : z.I ↦ X) z.nd z.all).symm_apply_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  let _ := z.dec
  exact (MeasurableEquiv.piMeasurableEquivTProd (π := fun _ : z.I ↦ X) z.nd z.all).measurable⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  let _ := z.dec
  exact (MeasurableEquiv.piMeasurableEquivTProd (π := fun _ : z.I ↦ X) z.nd z.all).symm.measurable⟩

end GapUnblockJB1187.Proofs
