import GapRelativeSliceIdentities.Article

namespace GapRelativeSliceIdentities.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,P,⟨h⟩,X⟩
  exact (MorphismProperty.Under.mkIdInitial P X).hom_ext _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,P,⟨h⟩,X⟩
  exact (MorphismProperty.Over.mkIdTerminal P X).hom_ext _ _⟩

end GapRelativeSliceIdentities.Proofs
