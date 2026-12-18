import GapDefinedValueData.Article

namespace GapDefinedValueData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X x
  exact Erased.out_mk x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X e
  exact Erased.mk_out e⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X x
  rfl⟩

end GapDefinedValueData.Proofs
