import GapFiniteCurrying.Article

namespace GapFiniteCurrying.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,p,f⟩
  exact Function.FromTypes.uncurry_curry f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,f⟩
  exact Function.OfArity.uncurry_curry f⟩

end GapFiniteCurrying.Proofs
