import GapRootedOrderData.Article

namespace GapRootedOrderData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro T x rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro x S rfl
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro x W a b ⟨rfl,rfl,rfl⟩
  exact Ordinal.typein_lt_type _ _⟩

end GapRootedOrderData.Proofs
