import GapExactComplexSplittings.Article

namespace GapExactComplexSplittings.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,S,s,⟨h⟩,⟨w⟩,⟨u⟩⟩
  exact (Splitting.ofExactOfSection S h s w u).f_r⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,S,r,⟨h⟩,⟨w⟩,⟨u⟩⟩
  exact (Splitting.ofExactOfRetraction S h r w u).s_g⟩

end GapExactComplexSplittings.Proofs
