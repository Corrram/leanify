import GapGeneratorSubstitutions.Article

namespace GapGeneratorSubstitutions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ G x _
  exact congrArg (fun y => (⟨x.1,x.2.2.1,y⟩ : GeneratorMorphData R A)) (Algebra.Generators.Hom.comp_id (x.2.2.2.2.comp x.2.2.2.1))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ G
  exact congrArg (fun y => (⟨G,G,y⟩ : GeneratorMorphData R A)) (Algebra.Generators.Hom.equivAlgHom.symm_apply_apply (Algebra.Generators.defaultHom G.2 G.2))⟩

end GapGeneratorSubstitutions.Proofs
