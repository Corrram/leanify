import GapValuationModels.Article

namespace GapValuationModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ G _ v
  exact v.2.strictMono'⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ G _ v
  exact v.2.strictMono'⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ G _ v
  exact map_mul v.v⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ v
  exact v.vle_total⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ v f _
  let _ := f.1
  exact f.2.strictMono⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ i
  exact ⟨0,i.i.zero_mem⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro R _ p
  exact p.pairing.root.injective⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro R _ s r a
  let _ := s.2
  obtain ⟨t,u,h⟩ := OreLocalization.oreCondition r a
  exact ⟨t,u,h⟩⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro R _ s r a
  let _ := s.2
  obtain ⟨t,u,h⟩ := AddOreLocalization.addOreCondition r a
  exact ⟨t,u,h⟩⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro R _ X _ _ r
  exact (Module.Presentation.tautologicalSolution R X).linearCombination_var_relation r⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro R _ X _ _ r
  exact (exteriorPower.presentation R r.1 X).linearCombination_var_relation r.2⟩

theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11
  intro R _ X _ _ p x _
  let _ := x.decR
  let _ := x.decG
  let _ := x.ringA
  let _ := x.alg
  let _ := x.modA
  let _ := x.tower
  exact (x.pres.restrictScalars x.base x.lifts).surjective_π⟩

end GapValuationModels.Proofs
