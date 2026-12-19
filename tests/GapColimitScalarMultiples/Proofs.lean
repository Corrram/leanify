import GapColimitScalarMultiples.Article

namespace GapColimitScalarMultiples.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ d
  let := d.cof; let := d.small; exact congrArg (fun z => (⟨d,z⟩ : ColimitScalarResult X)) (PresheafOfModules.ModuleColimit.smul_eq (M := d.M) d.hR d.hM (U := d.U) d.r d.m)⟩

end GapColimitScalarMultiples.Proofs
