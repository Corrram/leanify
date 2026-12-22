import GapIdentityConeLifts.Article

namespace GapIdentityConeLifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,j,F,a⟩
  exact ((idLiftsCone a).validLift).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,j,F,a⟩
  exact ((idLiftsCocone a).validLift).inv_hom_id⟩

end GapIdentityConeLifts.Proofs
