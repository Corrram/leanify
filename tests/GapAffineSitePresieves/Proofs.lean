import GapAffineSitePresieves.Article

namespace GapAffineSitePresieves.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,U,f⟩
  exact U.basicOpen_le f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,U,P⟩
  exact Scheme.AffineZariskiSite.presieveOfSections_sectionsOfPresieve P⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,U,P⟩
  exact Scheme.AffineZariskiSite.mem_grothendieckTopology⟩

end GapAffineSitePresieves.Proofs
