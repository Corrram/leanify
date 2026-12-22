import GapKummerAutomorphisms.Article

namespace GapKummerAutomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ L _ _ b x _
  let d := x.1
  let _ := d.property.1
  let _ := d.property.2.2.2
  exact congrArg (Sigma.mk d) ((autEquivRootsOfUnity d.property.2.1 d.property.2.2.1 L).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ L _ _ b x _ h
  let d := x.1
  let _ := d.property.1
  let _ := d.property.2.2.2
  exact (congrArg (autEquivRootsOfUnity d.property.2.1 d.property.2.2.1 L).symm h).trans (map_one _)⟩

end GapKummerAutomorphisms.Proofs
