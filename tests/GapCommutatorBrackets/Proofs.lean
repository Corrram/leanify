import GapCommutatorBrackets.Article

namespace GapCommutatorBrackets.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,h,x⟩
  exact sub_self _⟩

end GapCommutatorBrackets.Proofs
