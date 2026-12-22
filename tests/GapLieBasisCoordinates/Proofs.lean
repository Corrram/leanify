import GapLieBasisCoordinates.Article

namespace GapLieBasisCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ L _ _ b x _
  let _ := x.1.1.property
  let _ := Fintype.ofFinite x.1.1.val
  exact x.1.2.2.baseSupp_apply_h' x.2.1 x.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ L _ _ b
  rfl⟩

end GapLieBasisCoordinates.Proofs
