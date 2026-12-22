import GapExtendingDirectSums.Article

namespace GapExtendingDirectSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ b x _ h
  let d := x.1
  let _ := Classical.typeDecidableEq d.1
  exact (congrArg (DirectSum.lsetToSet (R := R) (M := fun i => (d.2.1 i).carrier) d.2.2.val.1 d.2.2.val.2 d.2.2.property) h).trans (map_zero (DirectSum.lsetToSet (R := R) (M := fun i => (d.2.1 i).carrier) d.2.2.val.1 d.2.2.val.2 d.2.2.property))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ b x _
  let d := x.1
  let _ := Classical.typeDecidableEq d.1
  exact map_zero (DirectSum.fromAddMonoid (β := fun i : d.2.2.val.2 => (d.2.1 i.val).carrier) (γ := R) ((DirectSum.setToSet (fun i => R →+ (d.2.1 i).carrier) d.2.2.val.1 d.2.2.val.2 d.2.2.property) x.2))⟩

end GapExtendingDirectSums.Proofs
