import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Splicing a chain and a cochain complex.
Regenerate the pin with

    lake exe leanify prepare tests/GapSplicedComplexes/article.tex --lean tests/GapSplicedComplexes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSplicedComplexes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSplicedComplexes "article.tex" "fnv1a64:767f2b501357f17b" with GapSplicedComplexes.vocabulary
