import GapIncidenceKernelEntries.Article

namespace GapIncidenceKernelEntries.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,h,f,i⟩
  intro x y
  rfl⟩

end GapIncidenceKernelEntries.Proofs
