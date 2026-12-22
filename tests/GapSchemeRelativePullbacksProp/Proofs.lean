import GapSchemeRelativePullbacksProp.Article

namespace GapSchemeRelativePullbacksProp.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨S,X,W,a,b,U,f,c,h,x⟩
  let := a
  let := b
  let := c
  have := h.down
  exact (U.pullbackCoverOverProp S f (Q := ⊤) (by trivial) (by trivial) (fun _ => by trivial)).exists_eq x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨S,X,W,a,b,U,f,c,h,x⟩
  let := a
  let := b
  let := c
  have := h.down
  exact (U.pullbackCoverOverProp' S f (Q := ⊤) (by trivial) (by trivial) (fun _ => by trivial)).exists_eq x⟩

end GapSchemeRelativePullbacksProp.Proofs
