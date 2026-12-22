import GapGeneratorTower.Article

namespace GapGeneratorTower.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  let d := x.1
  let _ := d.rs
  let _ := d.rt
  let _ := d.as₁
  let _ := d.as₂
  let _ := d.as₃
  let _ := d.tower
  refine congrArg (fun y => (⟨d,y⟩ : UpperTowerPolynomial R)) ?_
  change (d.Q.ofComp d.P).toAlgHom ((d.Q.toComp d.P).toAlgHom x.2) = _
  rw [Algebra.Generators.toComp_toAlgHom]
  exact Algebra.Generators.toAlgHom_ofComp_rename d.Q d.P x.2⟩

end GapGeneratorTower.Proofs
