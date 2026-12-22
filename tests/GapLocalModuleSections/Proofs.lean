import GapLocalModuleSections.Article

namespace GapLocalModuleSections.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,S,T,f,g⟩
  exact ((CompHausLike.LocallyConstantModule.functorToPresheaves.{1,0} (ULift.{1} ℤ) (P := fun _ => True)).map f).naturality g.op⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,Z,f,g⟩
  exact Functor.map_comp _ _ _⟩

end GapLocalModuleSections.Proofs
