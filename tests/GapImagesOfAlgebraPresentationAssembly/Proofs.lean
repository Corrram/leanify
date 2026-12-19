import GapImagesOfAlgebraPresentationAssembly.Article

namespace GapImagesOfAlgebraPresentationAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.s
  let _ := D.u
  change D.f D.j ∈ D.P.ker
  rw [← D.h]
  exact Ideal.subset_span (Set.mem_range_self _)⟩

end GapImagesOfAlgebraPresentationAssembly.Proofs
