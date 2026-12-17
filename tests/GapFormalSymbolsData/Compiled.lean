import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Logical symbols and field axioms.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalSymbolsData/article.tex --lean tests/GapFormalSymbolsData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalSymbolsData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalSymbolsData "article.tex" "fnv1a64:6eb12de6d102c0b4" with GapFormalSymbolsData.vocabulary
