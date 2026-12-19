import GapAffineSiteColimits.Article

namespace GapAffineSiteColimits.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro S
  exact IsColimit.desc_self _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,U⟩
  exact Iso.hom_inv_id _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,x⟩
  exact (Scheme.AffineZariskiSite.directedCover X).covers x⟩

end GapAffineSiteColimits.Proofs
