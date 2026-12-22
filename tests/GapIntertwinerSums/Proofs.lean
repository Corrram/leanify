import GapIntertwinerSums.Article

namespace GapIntertwinerSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,G,g,ρ,σ,x,y⟩
  exact map_add (Representation.IntertwiningMap.coeFnAddMonoidHom ρ σ) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,G,g,ρ,σ,x,y⟩
  exact map_add (Representation.IntertwiningMap.toLinearMapl ρ σ) x y⟩

end GapIntertwinerSums.Proofs
