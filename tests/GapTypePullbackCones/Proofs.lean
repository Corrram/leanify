import GapTypePullbackCones.Article

namespace GapTypePullbackCones.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,Z,f,g⟩
  exact IsLimit.lift_self _⟩

end GapTypePullbackCones.Proofs
