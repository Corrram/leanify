import GapBoundedComputationEvidence.Article

namespace GapBoundedComputationEvidence.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p,q,n,x⟩
  exact ⟨Nat.Partrec.Code.evaln_complete, Nat.Partrec.Code.evaln_complete, Nat.Partrec.Code.evaln_complete, Nat.Partrec.Code.evaln_complete, Nat.Partrec.Code.evaln_complete, Nat.Partrec.Code.evaln_complete, Nat.Partrec.Code.evaln_complete, Nat.Partrec.Code.evaln_complete⟩⟩

end GapBoundedComputationEvidence.Proofs
