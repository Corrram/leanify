import GapTopologicalRepresentationActions.Article

namespace GapTopologicalRepresentationActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,A,x⟩
  exact CategoryTheory.Iso.inv_hom_id_apply (TopRep.toActionFromAction A) x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,g,A,x⟩
  exact CategoryTheory.Iso.hom_inv_id_apply ((TopRep.TopRepEquivActionTop (k := ℝ) (G := G)).unitIso.app A) x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨G,g,A,z,x⟩
  rfl⟩

end GapTopologicalRepresentationActions.Proofs
