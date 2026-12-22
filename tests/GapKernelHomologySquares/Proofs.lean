import GapKernelHomologySquares.Article

namespace GapKernelHomologySquares.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,S,⟨h⟩⟩
  exact (ShortComplex.HomologyMapData.ofIsLimitKernelFork (𝟙 S) h _ (kernelIsKernel S.g) h _ (kernelIsKernel S.g) (𝟙 _) (by simp)).comm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,S,⟨h⟩,⟨g⟩⟩
  exact (ShortComplex.HomologyMapData.compatibilityOfZerosOfIsLimitKernelFork h g _ (kernelIsKernel S.g)).comm⟩

end GapKernelHomologySquares.Proofs
