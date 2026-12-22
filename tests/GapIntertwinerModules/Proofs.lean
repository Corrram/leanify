import GapIntertwinerModules.Article

namespace GapIntertwinerModules.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,G,g,ρ,σ,x⟩
  exact (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,G,g,ρ,x⟩
  exact (Representation.IntertwiningMap.equivAlgEnd ρ).symm_apply_apply x⟩

end GapIntertwinerModules.Proofs
