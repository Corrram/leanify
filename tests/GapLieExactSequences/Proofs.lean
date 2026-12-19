import GapLieExactSequences.Article

namespace GapLieExactSequences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ L _ _ e
  let _ := e.lieK
  let _ := e.algK
  exact e.seq.IsExtension⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ L _ _ b x _
  let e := x.1
  let _ := e.lieK
  let _ := e.algK
  let _ : LieAlgebra.IsExtension e.seq.incl e.seq.proj := e.seq.IsExtension
  exact congrArg (Sigma.mk e) ((LieAlgebra.IsExtension.kerEquivRange e.seq.incl e.seq.proj).symm_apply_apply x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ L _ _ b x _ h
  let e := x.1
  let _ := e.lieK
  let _ := e.algK
  let _ : LieAlgebra.IsExtension e.seq.incl e.seq.proj := e.seq.IsExtension
  exact (congrArg (LieAlgebra.IsExtension.kerEquivRange e.seq.incl e.seq.proj).symm h).trans (map_zero _)⟩

end GapLieExactSequences.Proofs
