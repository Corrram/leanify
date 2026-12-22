import GapCoalgebraMapActions.Article

namespace GapCoalgebraMapActions.Proofs
open Leanify.Types TensorProduct

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,B,a,b,f,g,h,x⟩
  let := a
  let := b
  exact congrFun h.down x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,B,a,b,f,h,x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,A,B,a,b,f,x⟩
  rfl⟩

end GapCoalgebraMapActions.Proofs
