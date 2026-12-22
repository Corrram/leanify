import GapStructureClosures.Article

namespace GapStructureClosures.Proofs
open Leanify.Types FirstOrder.Language

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,s,n,f,p⟩
  let _ := s
  exact p.fun_mem f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,s⟩
  let _ := s
  exact ⟨age.nonempty ℕ, age.hereditary ℕ⟩⟩

end GapStructureClosures.Proofs
