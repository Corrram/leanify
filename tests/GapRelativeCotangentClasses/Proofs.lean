import GapRelativeCotangentClasses.Article

namespace GapRelativeCotangentClasses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ P x _
  refine congrArg (fun y => (⟨x.1,y⟩ : ExtensionCotangentData R A)) ?_
  rw [← Algebra.Extension.cotangentExtendScalarsEquiv_symm_toLinearMap]
  exact x.1.cotangentExtendScalarsEquiv.apply_symm_apply x.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ P x _
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ A _ _ P x _
  refine congrArg (fun y => (⟨x.1,y⟩ : ExtensionCotangentData R A)) ?_
  simp only [Algebra.Extension.h1CotangentEquivCotangent, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl⟩

end GapRelativeCotangentClasses.Proofs
