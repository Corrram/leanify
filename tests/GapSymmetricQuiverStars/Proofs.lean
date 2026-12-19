import GapSymmetricQuiverStars.Article

namespace GapSymmetricQuiverStars.Proofs
open Leanify.Types Quiver

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,a,i,e⟩
  let := a
  exact (symmetrifyStar i).symm_apply_apply e⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,a,i,e⟩
  let := a
  exact (symmetrifyCostar i).symm_apply_apply e⟩

end GapSymmetricQuiverStars.Proofs
