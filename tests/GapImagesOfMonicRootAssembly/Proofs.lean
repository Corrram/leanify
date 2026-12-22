import GapImagesOfMonicRootAssembly.Article

namespace GapImagesOfMonicRootAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.u
  change D.p D.f = 0
  exact (show D.f ∈ RingHom.ker D.p from by
    rw [D.k]
    exact Ideal.subset_span (Set.mem_singleton _))⟩

end GapImagesOfMonicRootAssembly.Proofs
