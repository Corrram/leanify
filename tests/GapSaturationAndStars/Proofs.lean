import GapSaturationAndStars.Article

namespace GapSaturationAndStars.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ S x y h
  exact (S.mulSaturated h).1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ S x y h
  exact (S.addSaturated h).1⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ f
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ _ A _ _ _ _ S y h
  exact S.star_mem' h⟩

end GapSaturationAndStars.Proofs
