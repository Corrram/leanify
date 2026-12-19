import GapDirectSumFibers.Article

namespace GapDirectSumFibers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ b x _
  let d := x.1
  exact congrArg (Sigma.mk d) (((DirectSum.sigmaFiberAddEquiv (β := fun i => (d.2.2.2 i).carrier) d.2.2.1).trans (DirectSum.addEquivProd (fun j : Fin d.2.1 => DirectSum {i // d.2.2.1 i = j} (fun i => (d.2.2.2 i.val).carrier)))).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ b x _ h
  let d := x.1
  exact (congrArg ((DirectSum.sigmaFiberAddEquiv (β := fun i => (d.2.2.2 i).carrier) d.2.2.1).trans (DirectSum.addEquivProd (fun j : Fin d.2.1 => DirectSum {i // d.2.2.1 i = j} (fun i => (d.2.2.2 i.val).carrier)))) h).trans (map_zero ((DirectSum.sigmaFiberAddEquiv (β := fun i => (d.2.2.2 i).carrier) d.2.2.1).trans (DirectSum.addEquivProd (fun j : Fin d.2.1 => DirectSum {i // d.2.2.1 i = j} (fun i => (d.2.2.2 i.val).carrier)))))⟩

end GapDirectSumFibers.Proofs
