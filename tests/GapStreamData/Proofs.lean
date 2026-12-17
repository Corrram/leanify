import GapStreamData.Article

namespace GapStreamData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X x s _ rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X x s _ rfl
  exact Stream'.Seq.tail_cons x s⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X x s _ rfl
  exact Stream'.WSeq.tail_cons x s⟩

end GapStreamData.Proofs
