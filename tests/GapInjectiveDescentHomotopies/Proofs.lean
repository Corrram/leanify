import GapInjectiveDescentHomotopies.Article

namespace GapInjectiveDescentHomotopies.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,Y,P,Q,g,h⟩
  exact (InjectiveResolution.descHomotopyZero g h).zero 0 0 (by decide)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,X,Y,P,Q,f,g,k,⟨h,l⟩⟩
  exact (InjectiveResolution.descHomotopy f g k h l).zero 0 0 (by decide)⟩

end GapInjectiveDescentHomotopies.Proofs
