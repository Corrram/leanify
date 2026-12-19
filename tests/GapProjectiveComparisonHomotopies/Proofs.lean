import GapProjectiveComparisonHomotopies.Article

namespace GapProjectiveComparisonHomotopies.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,P⟩
  exact (ProjectiveResolution.liftIdHomotopy X P).zero 0 0 (by decide)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,X,Y,Z,f,g,P,Q,R⟩
  exact (ProjectiveResolution.liftCompHomotopy f g P Q R).zero 0 0 (by decide)⟩

end GapProjectiveComparisonHomotopies.Proofs
