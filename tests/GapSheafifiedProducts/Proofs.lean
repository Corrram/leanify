import GapSheafifiedProducts.Article

namespace GapSheafifiedProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro d
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro d
  let _ := d.cat
  let _ := d.ai
  let _ := d.asur
  let _ := d.pi
  let _ := d.ps
  exact congrArg (Sigma.mk d) (PresheafOfModules.Sheafify.one_smul (M₀ := d.M) (R := d.R) (A := d.A) d.α d.φ (X := d.U) d.m)⟩

end GapSheafifiedProducts.Proofs
