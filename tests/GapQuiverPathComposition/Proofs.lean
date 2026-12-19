import GapQuiverPathComposition.Article

namespace GapQuiverPathComposition.Proofs
open Leanify.Types Quiver

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,a,i,j,k,p,q⟩
  let := a
  exact Path.toList_comp p q⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,a,w,i,j,k,p,q⟩
  let := a
  exact Path.weight_comp w p q⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V,a,w,i,j,k,p,q⟩
  let := a
  exact Path.addWeight_comp w p q⟩

end GapQuiverPathComposition.Proofs
