import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Terminal and nonterminal symbols.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrammarSymbolSeparation/article.tex --lean tests/GapGrammarSymbolSeparation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrammarSymbolSeparation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrammarSymbolSeparation "article.tex" "fnv1a64:63ba9ec1c5903fdc" with GapGrammarSymbolSeparation.vocabulary
