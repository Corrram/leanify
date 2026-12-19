import GapListPairingRemainders.Article

namespace GapListPairingRemainders.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨a,b⟩
  exact List.map₂Left_eq_map₂Left' _ a b⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨a,b⟩
  exact List.map₂Right_eq_map₂Right' _ a b⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨k,l⟩
  exact List.dlookup_isSome⟩

end GapListPairingRemainders.Proofs
