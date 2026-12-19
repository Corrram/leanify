import GapFormalCoproductEvaluations.Article

namespace GapFormalCoproductEvaluations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,f,F,⟨h⟩⟩
  exact IsColimit.desc_self _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,f,F,⟨h⟩⟩
  exact IsLimit.lift_self _⟩

end GapFormalCoproductEvaluations.Proofs
