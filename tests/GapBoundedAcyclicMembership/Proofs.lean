import GapBoundedAcyclicMembership.Article

namespace GapBoundedAcyclicMembership.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,Y,f⟩
  change (HomotopyCategory.Plus.subcategoryAcyclic C).trW f ↔ HomotopyCategory.Plus.quasiIso C f
  rw [HomotopyCategory.Plus.quasiIso_eq_subcategoryAcyclic_trW]⟩

end GapBoundedAcyclicMembership.Proofs
