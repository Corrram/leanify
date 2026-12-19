import GapTopologicalRepresentationMorphisms.Article

namespace GapTopologicalRepresentationMorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,V,v,m,ρ,z,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,g,A,f,z,x⟩
  exact TopRep.hom_comm_apply f z x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨G,g,A,f,x⟩
  rfl⟩

end GapTopologicalRepresentationMorphisms.Proofs
