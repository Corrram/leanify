import GapRightFreydCokernelDescents.Article

namespace GapRightFreydCokernelDescents.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive.RightFreyd

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨h⟩,U,V,f⟩
  exact Candidate.π_desc _ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,⟨h⟩,U,V,f⟩
  exact (Candidate.isColimitCokernelCofork f).fac _ WalkingParallelPair.one⟩

end GapRightFreydCokernelDescents.Proofs
