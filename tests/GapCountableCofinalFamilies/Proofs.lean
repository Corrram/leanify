import GapCountableCofinalFamilies.Article

namespace GapCountableCofinalFamilies.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨P,p,D⟩
  intro x
  exact ⟨D.le_above x,D.above_mem x⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨P,p,x,D⟩
  exact ⟨Order.sequenceOfCofinals.monotone x D, Order.cofinal_meets_idealOfCofinals x D⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨P,p,S⟩
  intro h
  rfl⟩

end GapCountableCofinalFamilies.Proofs
