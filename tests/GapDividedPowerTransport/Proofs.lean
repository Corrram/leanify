import GapDividedPowerTransport.Article

namespace GapDividedPowerTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I,d,x,y⟩
  exact d.exp_add x.property y.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,d,e⟩
  exact (DividedPowers.equiv (show I.map e = I.map e from rfl)).symm_apply_apply d⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,I,d,f,h,x⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,I,d,x⟩
  rfl⟩

end GapDividedPowerTransport.Proofs
