import GapRationalSchemeRepresentatives.Article

namespace GapRationalSchemeRepresentatives.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f⟩
  exact f.toRationalMap_representative⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f⟩
  exact f.representative_toRationalMap_equiv⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,f⟩
  exact Scheme.PartialMap.id_compHom f⟩

end GapRationalSchemeRepresentatives.Proofs
