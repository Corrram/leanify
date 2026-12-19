import GapAbelianGroupDirectLimitMaps.Article

namespace GapAbelianGroupDirectLimitMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro A _ x
  let d := x.2.1
  let _ := d.str0
  let _ := Classical.typeDecidableEq x.1
  exact AddCommGroup.DirectLimit.lift_of A x.2.2.1.val x.2.2.1.property x.2.2.2.1 x.2.2.2.2⟩

end GapAbelianGroupDirectLimitMaps.Proofs
