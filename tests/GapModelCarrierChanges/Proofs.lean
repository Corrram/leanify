import GapModelCarrierChanges.Article

namespace GapModelCarrierChanges.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,T,M,⟨U,h⟩⟩
  exact ⟨rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,T,M⟩
  exact ⟨(equivShrink M).symm.trans _root_.Equiv.ulift.symm⟩⟩

end GapModelCarrierChanges.Proofs
