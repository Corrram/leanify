import GapRationalIdentityComposition.Article

namespace GapRationalIdentityComposition.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,h,f⟩
  have := h.down
  exact Scheme.PartialMap.id_comp f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,h,f⟩
  have := h.down
  exact Scheme.RationalMap.id_comp f⟩

end GapRationalIdentityComposition.Proofs
