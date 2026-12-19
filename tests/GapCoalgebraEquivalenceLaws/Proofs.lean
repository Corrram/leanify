import GapCoalgebraEquivalenceLaws.Article

namespace GapCoalgebraEquivalenceLaws.Proofs
open Leanify.Types TensorProduct

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,B,a,b,f,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,B,a,b,f,x⟩
  let := a
  let := b
  exact f.symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,A,B,a,b,f,g,h,k,x⟩
  rfl⟩

end GapCoalgebraEquivalenceLaws.Proofs
