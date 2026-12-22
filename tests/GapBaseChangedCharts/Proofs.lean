import GapBaseChangedCharts.Article

namespace GapBaseChangedCharts.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,Z,f,g,U,x⟩
  exact (Scheme.Pullback.openCoverOfBase' U f g).covers x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,S,T,a,b⟩
  exact Iso.hom_inv_id _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨S,T,M,f⟩
  rfl⟩

end GapBaseChangedCharts.Proofs
