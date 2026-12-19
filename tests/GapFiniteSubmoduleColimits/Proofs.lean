import GapFiniteSubmoduleColimits.Article

namespace GapFiniteSubmoduleColimits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,x⟩
  classical
  exact (Submodule.FG.directLimit R M).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,N,n,b,x⟩
  classical
  exact (Submodule.FG.rTensor.directLimit R M N).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,M,m,a,N,n,b,x⟩
  classical
  exact (Submodule.FG.lTensor.directLimit R M N).apply_symm_apply x⟩

end GapFiniteSubmoduleColimits.Proofs
