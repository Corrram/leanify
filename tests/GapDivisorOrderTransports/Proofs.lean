import GapDivisorOrderTransports.Article

namespace GapDivisorOrderTransports.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨M,m,⟨c⟩,⟨s⟩,u,v,d,⟨h⟩,x⟩
  exact (mkFactorOrderIsoOfFactorDvdEquiv (d := d) h).symm_apply_apply x⟩

end GapDivisorOrderTransports.Proofs
