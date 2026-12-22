import GapDegreewiseLiftObstructions.Article

namespace GapDegreewiseLiftObstructions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CochainComplex.Lifting

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,A,B,X,Y,t,i,p,b,⟨sq⟩,s,n⟩
  exact π_f_cochain₁_v_ι_f sq s (hπ := cokernel.condition i) (hι := kernel.condition p) (cokernelIsCokernel i) (kernelIsKernel p) n (n+1) rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,A,B,X,Y,t,i,p,b,⟨sq⟩,s,n⟩
  exact π_f_cochain₁_v_ι_f sq s (hπ := cokernel.condition i) (hι := kernel.condition p) (cokernelIsCokernel i) (kernelIsKernel p) n (n+1) rfl⟩

end GapDegreewiseLiftObstructions.Proofs
