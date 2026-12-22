import GapGeneratorScalarComparison.Article

namespace GapGeneratorScalarComparison.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ G x _
  exact congrArg (fun y => (⟨x.1,x.2.1,y⟩ : ExtendedGeneratorTensor R A)) ((MvPolynomial.algebraTensorAlgEquiv (σ := x.1.1) R x.2.1).symm_apply_apply x.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ G x _
  exact congrArg (fun y => (⟨x.1,x.2.1,y⟩ : ExtendedGeneratorPolynomial R A)) ((MvPolynomial.algebraTensorAlgEquiv (σ := x.1.1) R x.2.1).apply_symm_apply x.2.2)⟩

end GapGeneratorScalarComparison.Proofs
