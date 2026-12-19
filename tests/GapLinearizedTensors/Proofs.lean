import GapLinearizedTensors.Article

namespace GapLinearizedTensors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ G _ x
  have h := congrArg (fun f => f.toLinearMap x.2.2) (Representation.LinearizeMonoidal.μ_δ (k := R) x.1 x.2.1)
  exact congrArg (fun z => (⟨x.1,x.2.1,z⟩ : LinearizedProductData R G)) h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ G _ x h
  exact (congrArg (Representation.LinearizeMonoidal.δ (k := R) x.1 x.2.1) h).trans (map_zero _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ G _ x
  have h := congrArg (fun f => f.toLinearMap x.2.2) (Representation.LinearizeMonoidal.δ_μ (k := R) x.1 x.2.1)
  exact congrArg (fun z => (⟨x.1,x.2.1,z⟩ : LinearizedTensorData R G)) h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ G _ x h
  exact (congrArg (Representation.LinearizeMonoidal.μ (k := R) x.1 x.2.1) h).trans (map_zero _)⟩

end GapLinearizedTensors.Proofs
