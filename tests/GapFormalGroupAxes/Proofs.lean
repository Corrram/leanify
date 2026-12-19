import GapFormalGroupAxes.Article

namespace GapFormalGroupAxes.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,F⟩
  exact F.Xzero_eq_X⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,F⟩
  exact F.zeroX_eq_X⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,F,f⟩
  rfl⟩

end GapFormalGroupAxes.Proofs
