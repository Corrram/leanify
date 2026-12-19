import GapPartialGraphs.Article

namespace GapPartialGraphs.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, B, C, f, g, a, y⟩ h
  exact (PFun.mem_prodMap (f := f) (g := g) (x := (a,a)) (y := y)).mpr ((PFun.mem_prodLift (f := f) (g := g) (x := a) (y := y)).mp h)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, B, f, a, y⟩ h
  exact (PFun.mem_fix_iff (f := f) (a := a) (b := y)).mpr (.inl h)⟩

end GapPartialGraphs.Proofs
