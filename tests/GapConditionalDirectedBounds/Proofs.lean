import GapConditionalDirectedBounds.Article

namespace GapConditionalDirectedBounds.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,h,s,p,b,_u⟩
  exact isLUB_csSup p b⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,h,s,p,b,_u⟩
  exact isGLB_csInf p b⟩

end GapConditionalDirectedBounds.Proofs
