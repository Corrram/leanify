import GapStackActionData.Article

namespace GapStackActionData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,G,S,k,v,l,f⟩ a n rfl rfl
  exact Nat.cast_succ l.length⟩

end GapStackActionData.Proofs
