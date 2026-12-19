import GapBoundedDistributiveCarriers.Article

namespace GapBoundedDistributiveCarriers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X
  dsimp only
  intro x y
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,l,f,⟨h⟩⟩
  let _ : BoundedOrder L := (FinBddDistLat.of' L).isBoundedOrder
  intro x
  exact ⟨bot_le, le_top⟩⟩

end GapBoundedDistributiveCarriers.Proofs
