import GapForgettingEdgeDirections.Article

namespace GapForgettingEdgeDirections.Proofs
open Leanify.Types Quiver

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,a,H,i,j,e⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,W,a,b,F⟩
  let := a
  let := b
  exact CategoryTheory.ReflPrefunctor.comp_id F⟩

end GapForgettingEdgeDirections.Proofs
