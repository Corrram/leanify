import GapSchemeFiberPoints.Article

namespace GapSchemeFiberPoints.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f,x⟩
  exact f.fiberι_asFiber x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f,x⟩
  exact f.asFiberHom_fiberι x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,f,y⟩
  exact (f.fiberHomeo y).bijective⟩

end GapSchemeFiberPoints.Proofs
