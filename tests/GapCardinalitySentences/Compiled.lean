import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cardinality sentences and order symbols.
Regenerate the pin with

    lake exe leanify prepare tests/GapCardinalitySentences/article.tex --lean tests/GapCardinalitySentences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCardinalitySentences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCardinalitySentences "article.tex" "fnv1a64:63b95d103dc731cd" with GapCardinalitySentences.vocabulary
