import GapSmoothCotangentComparisons.Article

namespace GapSmoothCotangentComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,P,⟨h⟩,x⟩
  exact (Algebra.Extension.equivH1CotangentOfFormallySmooth P).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,P,⟨h⟩,Q,x,y⟩
  exact map_add ((Algebra.Extension.homInfinitesimal P Q).toRingHom) x y⟩

end GapSmoothCotangentComparisons.Proofs
