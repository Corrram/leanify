import GapMonoidAlgebraModules.Article

namespace GapMonoidAlgebraModules.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ R _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ R _ x
  change CategoryTheory.IsIso (Rep.equivalenceModuleMonoidAlgebra.counitIso.app x).hom
  infer_instance⟩

end GapMonoidAlgebraModules.Proofs
