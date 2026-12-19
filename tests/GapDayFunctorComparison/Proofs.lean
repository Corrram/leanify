import GapDayFunctorComparison.Article

namespace GapDayFunctorComparison.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,V,v,w,F,G,f⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,V,v,w,⟨l⟩,⟨p⟩,⟨q⟩,F,G⟩
  infer_instance⟩

end GapDayFunctorComparison.Proofs
