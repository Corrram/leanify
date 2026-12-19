import GapTypeParallelDiagrams.Article

namespace GapTypeParallelDiagrams.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f,g⟩
  exact IsLimit.lift_self _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f,g⟩
  exact IsColimit.desc_self _⟩

end GapTypeParallelDiagrams.Proofs
