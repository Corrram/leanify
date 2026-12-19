import GapFiberProductCharts.Article

namespace GapFiberProductCharts.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,Z,U,f,g,i⟩
  exact Iso.hom_inv_id _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,Z,U,f,g,i⟩
  exact Scheme.Pullback.t_id U f g i⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,Z,U,f,g,i,j,k⟩
  exact (Scheme.Pullback.gluing U f g).cocycle i j k⟩

end GapFiberProductCharts.Proofs
