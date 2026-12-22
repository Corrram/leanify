import GapMonoOverLatticeComparisons.Article

namespace GapMonoOverLatticeComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,A,B,D,f,g,⟨h⟩⟩
  exact Subsingleton.elim _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,A,B,D,f,g,⟨h⟩,⟨k⟩⟩
  exact Subsingleton.elim _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,A,⟨h⟩,⟨k⟩⟩
  exact Subsingleton.elim _ _⟩

end GapMonoOverLatticeComparisons.Proofs
