import GapFiniteChainsAndFlags.Article

namespace GapFiniteChainsAndFlags.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro l
  exact Acc.list_chain' (fun a _ => Nat.lt_wfRel.wf.apply a)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,⟨f,h,l,c⟩⟩
  intro i
  exact Flag.mem_rangeFin.mpr ⟨i,rfl⟩⟩

end GapFiniteChainsAndFlags.Proofs
