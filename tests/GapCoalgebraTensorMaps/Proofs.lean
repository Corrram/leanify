import GapCoalgebraTensorMaps.Article

namespace GapCoalgebraTensorMaps.Proofs
open Leanify.Types TensorProduct

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,B,a,b,x,y,z⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,B,a,b,f,g,x,y⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,A,B,a,b,f,x,y⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,A,B,a,b,f,x,y⟩
  rfl⟩

end GapCoalgebraTensorMaps.Proofs
