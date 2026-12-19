import GapDenseSchemeRestrictions.Article

namespace GapDenseSchemeRestrictions.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,S,f,a,b,U,h,k⟩
  exact fun e => e.restrictSource U h k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,S,f,a,b,U,h,k⟩
  exact fun e => e.restrictTarget U h k⟩

end GapDenseSchemeRestrictions.Proofs
