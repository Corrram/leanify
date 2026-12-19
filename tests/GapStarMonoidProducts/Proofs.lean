import GapStarMonoidProducts.Article

namespace GapStarMonoidProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ _ f
  apply StarMonoidHom.ext
  intro x
  change Star.star (f (Star.star x)) = f x
  exact (congrArg Star.star (f.map_star' x)).trans (star_star (f x))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ _ f
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ _ g
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X _ _ f x
  rfl⟩

end GapStarMonoidProducts.Proofs
