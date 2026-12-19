import GapAddMonoidAlgebraBialgebraMaps.Article

namespace GapAddMonoidAlgebraBialgebraMaps.Proofs
open Leanify.Types TensorProduct

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,M,N,m,n,f,x,r⟩
  let := m
  let := n
  exact AddMonoidAlgebra.mapDomainBialgHom_single f x r⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,M,N,m,n,f,x⟩
  let := m
  let := n
  exact (AddMonoidAlgebra.domCongrBialgEquiv R R f).symm_apply_apply x⟩

end GapAddMonoidAlgebraBialgebraMaps.Proofs
