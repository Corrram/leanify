import GapMonoOverFactorizations.Article

namespace GapMonoOverFactorizations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,P,f,⟨h⟩⟩
  exact Classical.choose_spec h⟩

end GapMonoOverFactorizations.Proofs
