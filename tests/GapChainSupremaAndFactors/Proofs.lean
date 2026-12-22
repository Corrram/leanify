import GapChainSupremaAndFactors.Article

namespace GapChainSupremaAndFactors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,l,h,S⟩
  intro T e
  exact e.length_eq⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,l,S⟩
  intro x
  exact ⟨fun h y hy => le_trans (ChainCompletePartialOrder.le_cSup S y hy) h, ChainCompletePartialOrder.cSup_le S x⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,l,f⟩
  intro x y
  rfl⟩

end GapChainSupremaAndFactors.Proofs
