import GapMarkedUnitDistanceDrawings.Article

namespace GapMarkedUnitDistanceDrawings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,E,h,v,p,i⟩
  rfl⟩

end GapMarkedUnitDistanceDrawings.Proofs
