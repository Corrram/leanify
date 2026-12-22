import GapOrderExtensionsData.Article

namespace GapOrderExtensionsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X a b rfl
  cases a <;> rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X x y a rfl h
  exact WithBotTop.coe_injective h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X _ a x rfl
  exact Heyting.Regular.toRegular_coe a⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro X _ a b x y rfl rfl h
  exact (toLinearExtension (α := X)).monotone (a := x) (b := y) h⟩

end GapOrderExtensionsData.Proofs
