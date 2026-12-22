import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Start symbols and left sides of rules.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrammarSymbolsData/article.tex --lean tests/GapGrammarSymbolsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrammarSymbolsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrammarSymbolsData "article.tex" "fnv1a64:f0e20dd8c539c94f" with GapGrammarSymbolsData.vocabulary
