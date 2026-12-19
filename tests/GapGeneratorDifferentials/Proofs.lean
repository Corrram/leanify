import GapGeneratorDifferentials.Article

namespace GapGeneratorDifferentials.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ G x _
  exact congrArg (Sigma.mk x.1.2.toExtension) (Algebra.Generators.cotangentSpaceBasis_apply x.1.2 x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ G x _
  exact congrFun (Algebra.Generators.cotangentRestrict_mk x.1.2 (u := id) Function.injective_id x.2.2) x.2.1⟩

end GapGeneratorDifferentials.Proofs
