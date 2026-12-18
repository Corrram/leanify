import GapRootDataSplittings.Article

namespace GapRootDataSplittings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro I ⟨a,b,d⟩
  exact congrArg (fun u : RootDatum I a.val b.val => (⟨a,b,u⟩ : IntegralRootDatum I)) d.flip_flip⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ N _ S s _ C _ h
  exact ⟨s,h.symm⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ N _ S s _ C _ h
  exact ⟨s,h.symm⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro R _ D ⟨d,x⟩ _
  exact congrArg (Sigma.mk d) (neg_neg x)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro R _ D ⟨d,x⟩ _
  exact congrArg (Sigma.mk d) (neg_neg x)⟩

end GapRootDataSplittings.Proofs
