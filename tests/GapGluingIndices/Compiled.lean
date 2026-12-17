import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Diagonal overlap maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapGluingIndices/article.tex --lean tests/GapGluingIndices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGluingIndices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGluingIndices "article.tex" "fnv1a64:4b00419c144db493" with GapGluingIndices.vocabulary
