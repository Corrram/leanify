import GapCommutingLieSums.Article

namespace GapCommutingLieSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ L _ _ b x _
  let d := x.1
  let _ := Classical.decEq d.1
  exact congrArg (Sigma.mk d) (DirectSum.of_eq_same (β := (fun i => ↥(d.2.2.val i))) d.2.1 x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ L _ _ b x _
  let d := x.1
  let _ := Classical.decEq d.1
  exact DirectSum.toModule_lof R (φ := fun i : d.1 => (d.2.2.val i).incl.toLinearMap) d.2.1 x.2⟩

end GapCommutingLieSums.Proofs
