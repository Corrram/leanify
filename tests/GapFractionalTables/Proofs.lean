import GapFractionalTables.Article

namespace GapFractionalTables.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,m,w,x⟩
  simp [FractionalOperation.tt]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,n,t,x⟩
  simp [ValuedCSP.Instance.evalSolution]⟩

end GapFractionalTables.Proofs
