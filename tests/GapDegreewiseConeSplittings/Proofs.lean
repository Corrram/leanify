import GapDegreewiseConeSplittings.Article

namespace GapDegreewiseConeSplittings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  exact congrArg (fun y => (⟨_,_,y⟩ : Leanify.Types.ArrowsOf C)) (CochainComplex.homOfDegreewiseSplit_f x.1 x.2.1 x.2.2)⟩

end GapDegreewiseConeSplittings.Proofs
