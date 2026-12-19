import GapCentralIntertwiners.Article

namespace GapCentralIntertwiners.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,G,g,ρ,z,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,G,g,ρ,x,y⟩
  exact map_mul (Representation.IntertwiningMap.centralAlgebraMulHom ρ) x y⟩

end GapCentralIntertwiners.Proofs
