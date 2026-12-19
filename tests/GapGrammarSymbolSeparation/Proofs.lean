import GapGrammarSymbolSeparation.Article

namespace GapGrammarSymbolSeparation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨T,N,t,n⟩
  exact fun h => nomatch h⟩

end GapGrammarSymbolSeparation.Proofs
