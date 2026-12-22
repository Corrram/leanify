import GapFiniteGaloisRestrictions.Article

namespace GapFiniteGaloisRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ E _ _ _ x
  exact (InfiniteGalois.mulEquivToLimit F E).left_inv x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro F _ E _ _ _ x
  exact (InfiniteGalois.mulEquivToLimit F E).right_inv x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro F _ E _ _ _ x
  rfl⟩

end GapFiniteGaloisRestrictions.Proofs
