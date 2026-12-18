import GapLazyObservationData.Article

namespace GapLazyObservationData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X s h
  unfold Stream'.Seq.ofMLList
  rw [Stream'.Seq.corec_eq]
  rw [h]
  rfl⟩

end GapLazyObservationData.Proofs
