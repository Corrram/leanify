import GapScalarActionColimits.Article

namespace GapScalarActionColimits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ D
  let := D.a
  exact congrArg (Sigma.mk D) (((ModuleCat.HasColimit.colimitCocone D.F).ι.app D.j).hom.map_smul D.r D.z).symm⟩

end GapScalarActionColimits.Proofs
