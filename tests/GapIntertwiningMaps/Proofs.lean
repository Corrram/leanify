import GapIntertwiningMaps.Article

namespace GapIntertwiningMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ G _ e
  exact e.2.2.2.2.toLinearEquiv.bijective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ e
  exact e.2.2.toLinearEquiv.bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro K _ V _ _ P Q f _
  exact f.2.2.bijective_weightMap⟩

end GapIntertwiningMaps.Proofs
