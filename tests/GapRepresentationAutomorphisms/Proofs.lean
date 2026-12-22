import GapRepresentationAutomorphisms.Article

namespace GapRepresentationAutomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ R _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ R _ x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ R _ x h
  change x.2.symm = x.2 at h
  change x.2.trans x.2 = _
  exact (congrArg (fun y => x.2.trans y) h.symm).trans x.2.trans_symm⟩

end GapRepresentationAutomorphisms.Proofs
