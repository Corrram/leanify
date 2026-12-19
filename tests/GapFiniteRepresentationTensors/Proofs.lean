import GapFiniteRepresentationTensors.Article

namespace GapFiniteRepresentationTensors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,A,B,x⟩
  let e := FDRep.dualTensorIsoLinHom A.ρ B
  exact congrArg (fun f : CategoryTheory.End (FDRep.of (Representation.linHom A.ρ B.ρ)) => f.hom x) e.inv_hom_id⟩

end GapFiniteRepresentationTensors.Proofs
