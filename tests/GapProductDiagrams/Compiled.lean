import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reindexing products.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductDiagrams/article.tex --lean tests/GapProductDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductDiagrams "article.tex" "fnv1a64:73e718c7661935e4" with GapProductDiagrams.vocabulary
