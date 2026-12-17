import GapAutomatonPathData.Article

namespace GapAutomatonPathData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X ⟨Γ,M,s,t,w,p⟩
  classical
  change s ∈ p.supp
  cases p <;> simp⟩

end GapAutomatonPathData.Proofs
