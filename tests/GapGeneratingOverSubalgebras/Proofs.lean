import GapGeneratingOverSubalgebras.Article

namespace GapGeneratingOverSubalgebras.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ G x _
  exact congrArg (fun y => (⟨x.1,x.2.1,y⟩ : IntermediateGeneratorPolynomial R A)) ((Algebra.Generators.toExtendScalars (S := x.2.1) x.1.2).toAlgHom_X x.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ G x _
  rfl⟩

end GapGeneratingOverSubalgebras.Proofs
