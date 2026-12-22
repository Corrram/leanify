import GapDividedPowerUniversalRelations.Article

namespace GapDividedPowerUniversalRelations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,n,x⟩
  exact DividedPowerAlgebra.lift'_apply_dp (R := R) (f := fun z : ℕ × M => DividedPowerAlgebra.dp R z.1 z.2) (fun _ => DividedPowerAlgebra.dp_zero) (fun _ _ _ => DividedPowerAlgebra.dp_smul) (fun _ _ _ => DividedPowerAlgebra.dp_mul) (fun _ _ _ => DividedPowerAlgebra.dp_add) n x⟩

end GapDividedPowerUniversalRelations.Proofs
