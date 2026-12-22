import GapGradedCoefficientSums.Article

namespace GapGradedCoefficientSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ b x _
  let d := x.1
  let _ := d.property
  exact DirectSum.coeRingHom_of d.val 0 x.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ b x _ h
  let d := x.1
  let _ := d.property
  change (DirectSum.mulHom (fun i : ℕ => ↥(d.val i))) x.2 x.2 = 0
  exact (congrArg ((DirectSum.mulHom (fun i : ℕ => ↥(d.val i))) x.2) h).trans (map_zero _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ b x _
  let d := x.1
  let _ := d.property
  exact congrArg (Sigma.mk d) ((DirectSum.liftRingHom (A := (fun i : ℕ => ↥(d.val i))) (R := R)).apply_symm_apply x.2)⟩

end GapGradedCoefficientSums.Proofs
