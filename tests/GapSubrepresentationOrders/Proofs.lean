import GapSubrepresentationOrders.Article

namespace GapSubrepresentationOrders.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,G,g,ρ,x⟩
  exact (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,M,m,u,x⟩
  exact (Subrepresentation.submoduleSubrepresentationOrderIso (A := R) (G := G) (M := M)).symm_apply_apply x⟩

end GapSubrepresentationOrders.Proofs
