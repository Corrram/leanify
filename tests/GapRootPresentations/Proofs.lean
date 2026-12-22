import GapRootPresentations.Article

namespace GapRootPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,f,h,x⟩
  exact h.map_repr x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,f,h,x⟩
  exact (IsAdjoinRoot.adjoinRootAlgEquiv h).apply_symm_apply x⟩

end GapRootPresentations.Proofs
