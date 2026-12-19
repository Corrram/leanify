import GapRootedQuiverDistances.Article

namespace GapRootedQuiverDistances.Proofs
open Leanify.Types Quiver

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,a,r,i,h,p⟩
  let := a
  have := h.down
  exact shortest_path_spec r p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,a,r,h⟩
  let := a
  have := h.down
  exact ⟨inferInstance⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V,a,i,j,k,p,e⟩
  rfl⟩

end GapRootedQuiverDistances.Proofs
