import GapFiniteFamilyExtension.Article

namespace GapFiniteFamilyExtension.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨s,⟨a,h⟩,b,f⟩
  exact ⟨(Finset.consPiProdEquiv (fun _ => ℕ) h).apply_symm_apply _, (Finset.insertPiProdEquiv (fun _ => ℕ) h).apply_symm_apply _⟩⟩

end GapFiniteFamilyExtension.Proofs
