import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reindexing coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapCofanIndexComparisons/article.tex --lean tests/GapCofanIndexComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCofanIndexComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCofanIndexComparisons "article.tex" "fnv1a64:428e6855a1a22022" with GapCofanIndexComparisons.vocabulary
