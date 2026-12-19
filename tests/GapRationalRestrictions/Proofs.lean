import GapRationalRestrictions.Article

namespace GapRationalRestrictions.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f,U,h,k⟩
  exact f.restrict_toRationalMap U h k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f,U,h,k,x⟩
  exact f.fromSpecStalkOfMem_restrict h.down k.down x.property⟩

end GapRationalRestrictions.Proofs
