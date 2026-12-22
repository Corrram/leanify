import GapBimoduleAssociatorDescents.Article

namespace GapBimoduleAssociatorDescents.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Bimod.AssociatorBimod

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,⟨h⟩,⟨l⟩,⟨r⟩,R,S,T,U,P,Q,L⟩
  unfold hom
  exact coequalizer.π_desc _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,⟨h⟩,⟨l⟩,⟨r⟩,R,S,T,U,P,Q,L⟩
  unfold Bimod.AssociatorBimod.inv
  exact coequalizer.π_desc _ _⟩

end GapBimoduleAssociatorDescents.Proofs
