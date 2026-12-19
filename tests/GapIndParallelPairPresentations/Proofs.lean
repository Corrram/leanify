import GapIndParallelPairPresentations.Article

namespace GapIndParallelPairPresentations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,A,B,f,g,P⟩
  exact (P.parallelPairIsoParallelPairCompYoneda).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,A,B,f,g,P⟩
  exact (P.parallelPairIsoParallelPairCompIndYoneda).inv_hom_id⟩

end GapIndParallelPairPresentations.Proofs
