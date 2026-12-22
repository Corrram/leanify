import GapIntertwinerEquivalences.Article

namespace GapIntertwinerEquivalences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,G,g,ρ,σ,f,⟨h⟩,x⟩
  exact ((Representation.IntertwiningMap.ofBijective f h).toLinearEquiv).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,G,g,ρ,σ,⟨h⟩,x⟩
  exact ((Representation.Equiv.dualTensorHom ρ σ).toLinearEquiv).apply_symm_apply x⟩

end GapIntertwinerEquivalences.Proofs
