import GapContinuousResolution.Article

namespace GapContinuousResolution.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, G, t, s, ⟨h⟩, X, n⟩
  exact TopRep.d_comp_d X n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, G, t, s, ⟨h⟩, X, n⟩
  exact (TopRep.homogeneousCochains X).d_comp_d n (n+1) (n+2)⟩

end GapContinuousResolution.Proofs
