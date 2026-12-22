import GapMaximalFilterAssembly.Article

namespace GapMaximalFilterAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,f,⟨h⟩,⟨i⟩⟩
  rfl⟩

end GapMaximalFilterAssembly.Proofs
