import GapRationalFunctionInverses.Article

namespace GapRationalFunctionInverses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ x
  exact one_div x.val⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ x
  exact zero_sub x.val⟩

end GapRationalFunctionInverses.Proofs
