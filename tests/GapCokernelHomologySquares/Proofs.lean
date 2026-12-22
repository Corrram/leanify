import GapCokernelHomologySquares.Article

namespace GapCokernelHomologySquares.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,S,⟨h⟩⟩
  exact (ShortComplex.HomologyMapData.ofIsColimitCokernelCofork (𝟙 S) h _ (cokernelIsCokernel S.f) h _ (cokernelIsCokernel S.f) (𝟙 _) (by simp)).comm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,S,⟨h⟩,⟨g⟩⟩
  exact (ShortComplex.HomologyMapData.compatibilityOfZerosOfIsColimitCokernelCofork g h _ (cokernelIsCokernel S.f)).comm⟩

end GapCokernelHomologySquares.Proofs
