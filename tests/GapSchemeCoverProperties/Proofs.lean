import GapSchemeCoverProperties.Article

namespace GapSchemeCoverProperties.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,U,x⟩
  exact U.covers x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,U,Q,h,x⟩
  exact U.exists_eq x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,U,f,i⟩
  exact U.pullbackHom_map f i⟩

end GapSchemeCoverProperties.Proofs
