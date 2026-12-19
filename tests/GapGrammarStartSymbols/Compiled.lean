import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Start symbols.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrammarStartSymbols/article.tex --lean tests/GapGrammarStartSymbols/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrammarStartSymbols.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrammarStartSymbols "article.tex" "fnv1a64:34346ce697764f4f" with GapGrammarStartSymbols.vocabulary
