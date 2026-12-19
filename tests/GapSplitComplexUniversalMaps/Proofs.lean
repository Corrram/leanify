import GapSplitComplexUniversalMaps.Article

namespace GapSplitComplexUniversalMaps.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,S,t⟩
  exact t.fIsKernel.lift_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,S,t⟩
  exact t.gIsCokernel.desc_self⟩

end GapSplitComplexUniversalMaps.Proofs
