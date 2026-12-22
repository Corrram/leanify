import GapZeroEndpointSplittings.Article

namespace GapZeroEndpointSplittings.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,S,⟨x⟩,⟨y⟩⟩
  exact (Splitting.ofIsZeroOfIsIso S x y).s_g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,S,⟨x⟩,⟨y⟩⟩
  exact (Splitting.ofIsIsoOfIsZero S x y).f_r⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,a,S,⟨x⟩,⟨y⟩,⟨z⟩⟩
  exact (Splitting.ofIsZero S x y z).f_r⟩

end GapZeroEndpointSplittings.Proofs
