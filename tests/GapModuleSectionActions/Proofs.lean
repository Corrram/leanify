import GapModuleSectionActions.Article

namespace GapModuleSectionActions.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,M,U,r,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f,U⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,f,h,M⟩
  have := h.down
  infer_instance⟩

end GapModuleSectionActions.Proofs
