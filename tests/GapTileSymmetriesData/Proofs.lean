import GapTileSymmetriesData.Article

namespace GapTileSymmetriesData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro p
  refine congrArg (fun s : Set p.1.1.G => (⟨p.1.1, s⟩ : PlacementSet)) ?_
  ext g
  let _ : Group p.1.1.G := p.1.1.group
  simp only [Set.mem_ofPred_eq, QuotientGroup.eq, inv_one, one_mul, SetLike.mem_coe]⟩

end GapTileSymmetriesData.Proofs
