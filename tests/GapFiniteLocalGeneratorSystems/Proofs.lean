import GapFiniteLocalGeneratorSystems.Article

namespace GapFiniteLocalGeneratorSystems.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ D
  let _ := D.d
  let _ := D.e
  let _ := D.p
  let _ := (D.p.isFiniteType D.i).finite
  let _ := Fintype.ofFinite (D.H.generators D.i).I
  exact congrArg (fun m : ℕ => (m : ℝ)) (Nat.card_eq_fintype_card (α := (D.H.generators D.i).I))⟩

end GapFiniteLocalGeneratorSystems.Proofs
