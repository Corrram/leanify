import GapFiniteIndexInduction.Article

namespace GapFiniteIndexInduction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,S,d,A,z,x⟩
  exact Rep.indToCoindAux_self z x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,S,d,A,⟨j⟩,x⟩
  exact LinearMap.congr_fun (Rep.indToCoind_coindToInd (A := A)) x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,S,d,A,⟨j⟩,x⟩
  exact CategoryTheory.Iso.inv_hom_id_apply ((Rep.indCoindNatIso R S).app A) x⟩

end GapFiniteIndexInduction.Proofs
