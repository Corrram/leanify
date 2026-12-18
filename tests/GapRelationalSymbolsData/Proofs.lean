import GapRelationalSymbolsData.Article

namespace GapRelationalSymbolsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,s⟩
  cases s
  norm_num⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,s⟩
  cases s
  norm_num⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,n,s⟩
  cases n with
  | zero => norm_num
  | succ n => cases s⟩

end GapRelationalSymbolsData.Proofs
