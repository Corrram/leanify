import GapImagesOfAffineSpanAssembly.Article

namespace GapImagesOfAffineSpanAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.u
  have p : affineSpan D.R (Set.range D.f) ≤ AffineSubspace.mk (k := D.R) D.S D.l := affineSpan_le.mpr (by rintro _ ⟨i,rfl⟩; exact D.t i)
  rw [D.k] at p
  exact p (by trivial)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.u
  change D.y ∈ affineSpan D.R (Set.range D.f)
  rw [D.k]
  trivial⟩

end GapImagesOfAffineSpanAssembly.Proofs
