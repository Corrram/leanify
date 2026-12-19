import GapBasisFractionalParts.Article

namespace GapBasisFractionalParts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro I _ x h
  let _ := Fintype.ofFinite I
  exact congrArg (Prod.mk x.1) (ZSpan.ceil_eq_self_of_mem x.1 x.2 h)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro I _ x
  let _ := Fintype.ofFinite I
  exact (ZSpan.fractRestrict x.1 x.2).property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro I _ x
  let _ := Fintype.ofFinite I
  exact Module.Basis.ofZLatticeComap_apply ℝ x.1 x.2.2.1 x.2.1 x.2.2.2⟩

end GapBasisFractionalParts.Proofs
