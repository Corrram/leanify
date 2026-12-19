import GapContinuousCohomologyFunctoriality.Article

namespace GapContinuousCohomologyFunctoriality.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,t,⟨a⟩,A,φ,f,n,x,y⟩
  exact map_add ((ContinuousCohomology.resolutionMap φ f n).hom) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,g,t,⟨a⟩,A,φ,f,n,x,y⟩
  exact map_add (((ContinuousCohomology.cochainsMap φ f).f n).hom) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨G,g,t,⟨a⟩,A,φ,f,n,x,y⟩
  exact map_add ((ContinuousCohomology.cocyclesMap φ f n).hom) x y⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨G,g,t,⟨a⟩,A,φ,f,n,x,y⟩
  exact map_add ((ContinuousCohomology.map φ f n).hom) x y⟩

end GapContinuousCohomologyFunctoriality.Proofs
