import GapQuadraticProjections.Article

namespace GapQuadraticProjections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro R _ X _ _ P Q f ⟨rfl,rfl⟩ x y rfl
  exact f.2.2.map_app' x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ X _ _ P Q f _
  exact f.2.2.toLinearEquiv.bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro K _ V _ _ P Q f _
  exact f.2.2.bijective_coweightMap⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro R _ X _ _ d u _ x rfl
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ X _ _ f
  exact ⟨f.left_inv.injective,f.right_inv.surjective⟩⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ X _ _ p
  exact ⟨p.f,p.monic_f,p.hasMap.1⟩⟩

end GapQuadraticProjections.Proofs
