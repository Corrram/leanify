import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): First order languages.
Regenerate the pin with

    lake exe leanify prepare tests/GapFirstOrderSymbolFamilies/article.tex --lean tests/GapFirstOrderSymbolFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFirstOrderSymbolFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFirstOrderSymbolFamilies "article.tex" "fnv1a64:7d6279f382543274" with GapFirstOrderSymbolFamilies.vocabulary
