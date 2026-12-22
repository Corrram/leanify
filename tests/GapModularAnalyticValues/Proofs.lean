import GapModularAnalyticValues.Article

namespace GapModularAnalyticValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨k,f,z⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨k,⟨hk⟩,f,t⟩
  rfl⟩

end GapModularAnalyticValues.Proofs
