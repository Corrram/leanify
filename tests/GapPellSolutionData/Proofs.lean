import GapPellSolutionData.Article

namespace GapPellSolutionData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro p d x y ⟨rfl,rfl,rfl⟩
  exact_mod_cast p.2.prop⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro p s rfl
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro p s rfl
  rfl⟩

end GapPellSolutionData.Proofs
