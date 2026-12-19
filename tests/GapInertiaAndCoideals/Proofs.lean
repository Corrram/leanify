import GapInertiaAndCoideals.Article

namespace GapInertiaAndCoideals.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ R _ d g h
  let _ := d.1
  exact Ideal.mem_inertia.mpr (h g)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ I x hx h
  change x.1 = I at hx
  subst I
  let _ := x.1.2.1
  change x.1.2.2.IsCoideal at h
  exact h.counit_eq_zero x.2.property⟩

end GapInertiaAndCoideals.Proofs
