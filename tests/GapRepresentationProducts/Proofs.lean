import GapRepresentationProducts.Article

namespace GapRepresentationProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ R _ x
  exact congrArg (Sigma.mk (Rep.of (x.1.ρ.prod x.2.ρ))) (Representation.IntertwiningMap.range_inl (ρ := x.1.ρ) (σ := x.2.ρ))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ R _ x
  exact Representation.IntertwiningMap.fst_surjective x.1.ρ x.2.ρ⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ R _ x
  exact congrArg (Sigma.mk (Rep.of (x.1.ρ.prod x.2.ρ))) (Representation.IntertwiningMap.range_inr (ρ := x.1.ρ) (σ := x.2.ρ))⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ R _ x
  exact Representation.IntertwiningMap.snd_surjective x.1.ρ x.2.ρ⟩

end GapRepresentationProducts.Proofs
