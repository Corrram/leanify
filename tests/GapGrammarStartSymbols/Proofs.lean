import GapGrammarStartSymbols.Article

namespace GapGrammarStartSymbols.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨T,N,x,r⟩
  rfl⟩

end GapGrammarStartSymbols.Proofs
