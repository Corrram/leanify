import GapInvariantIntertwiners.Article

namespace GapInvariantIntertwiners.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,G,g,ρ,σ,x⟩
  exact (Representation.invariantsEquivIntertwiningMap ρ σ).apply_symm_apply x⟩

end GapInvariantIntertwiners.Proofs
