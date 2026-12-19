import GapLieCocycleTranslations.Article

namespace GapLieCocycleTranslations.Proofs
open Leanify.Types
open LieAlgebra LieModule.Cohomology

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,L,l,a,M,m,b,n,⟨v⟩,c,g,f,h,x⟩
  exact (LieAlgebra.LieEquiv.ofCoboundary c g f h.down).symm_apply_apply x⟩

end GapLieCocycleTranslations.Proofs
