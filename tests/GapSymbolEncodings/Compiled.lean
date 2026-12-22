import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Encoding terminals and nonterminals.
Regenerate the pin with

    lake exe leanify prepare tests/GapSymbolEncodings/article.tex --lean tests/GapSymbolEncodings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSymbolEncodings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSymbolEncodings "article.tex" "fnv1a64:9751333b270b0e8e" with GapSymbolEncodings.vocabulary
