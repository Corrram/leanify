import GapHomologySegmentMorphisms.Article

namespace GapHomologySegmentMorphisms.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits HomologicalComplex.HomologySequence

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,S,T,f,i⟩
  exact CategoryTheory.ComposableArrows.naturality' (mapComposableArrows₂ f i) 0 1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,S,T,f,⟨h⟩,⟨k⟩,i⟩
  exact CategoryTheory.ComposableArrows.naturality' (mapComposableArrows₅ f h k i (i+1) rfl) 0 1⟩

end GapHomologySegmentMorphisms.Proofs
