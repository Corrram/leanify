import GapSumComponents.Article

namespace GapSumComponents.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ M _ _ d v _
  let _ := Classical.decEq v.1.1
  exact DirectSum.coeLinearMap_lof v.1.2 v.2.1 v.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ M _ _ d v _ h
  let _ := Classical.decEq v.1.1
  exact (congrArg (DirectSum.coeLinearMap v.1.2) h).trans (map_zero _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ M _ _ d v _ h
  let _ := Classical.decEq v.1.1
  change DirectSum.toModule R v.1.1 M v.2 = 0
  change ∀ i, v.2 i = 0 at h
  ext i z
  simp [h]⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ M _ _ d v _ h
  let _ := Classical.decEq v.1.1
  change DirectSum.toAddMonoid v.2 = 0
  change ∀ i, v.2 i = 0 at h
  ext i z
  simp [h]⟩

end GapSumComponents.Proofs
