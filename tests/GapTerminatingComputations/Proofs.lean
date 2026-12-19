import GapTerminatingComputations.Article

namespace GapTerminatingComputations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,⟨⟨a,b⟩,h⟩⟩
  constructor
  · dsimp only
    rw [PFun.fixInduction_spec]
  · exact (PFun.fixInduction' (C := fun _ => {x // Sum.inl b ∈ f x}) h (fun x hx => ⟨x,hx⟩) (fun _ _ _ _ t => t)).property⟩

end GapTerminatingComputations.Proofs
