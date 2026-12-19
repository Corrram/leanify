import GapGrpCatReduction.Article

namespace GapGrpCatReduction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ d
  let := d.smallF
  let := d.smallG
  exact congrArg (fun z => (⟨d,equivShrink.{0} ↥(d.G.obj d.U) ((d.τ.app d.U) z)⟩ : GrpCatShrunkElement X)) ((equivShrink.{0} ↥(d.F.obj d.U)).symm_apply_apply d.u)⟩

end GapGrpCatReduction.Proofs
