import GapFunctionData.Article

namespace GapFunctionData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X Y f x A h
  exact (h x).mpr rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X Y f g p ⟨rfl, rfl⟩ x y rfl rfl
  exact p.2.2.property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X x f rfl
  exact Nat.cast_zero⟩

end GapFunctionData.Proofs
