import GapArithmeticHeights.Article

namespace GapArithmeticHeights.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K, f, h, I, ⟨i⟩, ⟨x, hx⟩⟩
  exact Height.one_le_mulHeight (fun i : x.support => x i)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K, f, h, I, ⟨i⟩, ⟨x, hx⟩⟩
  exact Height.logHeight_nonneg (fun i : I => x i)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨K, f, h, I, ⟨i⟩, ⟨x, hx⟩⟩
  exact Height.one_le_mulHeight x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨K, f, h, I, ⟨i⟩, ⟨x, hx⟩⟩
  exact Height.logHeight_nonneg x⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨K, f, h, x⟩
  exact Height.one_le_mulHeight₁ x⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro ⟨K, f, h, x⟩
  exact Height.zero_le_logHeight₁ x⟩

end GapArithmeticHeights.Proofs
