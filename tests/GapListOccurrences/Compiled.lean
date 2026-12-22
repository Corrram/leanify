import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pairs of occurrences and cyclic lists.
Regenerate the pin with

    lake exe leanify prepare tests/GapListOccurrences/article.tex --lean tests/GapListOccurrences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapListOccurrences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapListOccurrences "article.tex" "fnv1a64:e67ab4cae99d3d23" with GapListOccurrences.vocabulary
