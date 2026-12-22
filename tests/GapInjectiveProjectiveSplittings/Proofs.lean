import GapInjectiveProjectiveSplittings.Article

namespace GapInjectiveProjectiveSplittings.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,S,⟨h⟩,⟨w⟩⟩
  exact (h.splittingOfInjective).f_r⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,S,⟨h⟩,⟨w⟩⟩
  exact (h.splittingOfProjective).s_g⟩

end GapInjectiveProjectiveSplittings.Proofs
