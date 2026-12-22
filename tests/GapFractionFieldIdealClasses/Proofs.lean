import GapFractionFieldIdealClasses.Article

namespace GapFractionFieldIdealClasses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,K,k,a,⟨d⟩,⟨h⟩,x⟩
  exact (ClassGroup.equiv (R := R) K).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,K,k,a,⟨d⟩,⟨h⟩,I,u,f⟩
  rfl⟩

end GapFractionFieldIdealClasses.Proofs
