import GapCocommutativeStructureMaps.Article

namespace GapCocommutativeStructureMaps.Proofs
open Leanify.Types TensorProduct

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,A,a,h,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,A,a,x⟩
  let := a
  exact (GroupLike.valEquiv (R := R) (A := A)).symm_apply_apply x⟩

end GapCocommutativeStructureMaps.Proofs
