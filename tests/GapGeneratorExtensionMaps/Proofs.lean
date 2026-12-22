import GapGeneratorExtensionMaps.Article

namespace GapGeneratorExtensionMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ G H f _ x _
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ x
  exact congrArg (fun y => (⟨x.2.toExtension,x.2.toExtension,y⟩ : ExtensionMorphData R A)) (Algebra.Generators.Hom.toExtensionHom_id x.2)⟩

end GapGeneratorExtensionMaps.Proofs
