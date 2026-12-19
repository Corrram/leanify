import GapOrientedHnnMaps.Article

namespace GapOrientedHnnMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ d x _
  exact HNNExtension.toSubgroupEquiv_neg_apply x.1.iso x.2.1 x.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ d x _ h
  exact congrArg Neg.neg h⟩

end GapOrientedHnnMaps.Proofs
