import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal constructions in types.
Regenerate the pin with

    lake exe leanify prepare tests/GapTypePairDiagrams/article.tex --lean tests/GapTypePairDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTypePairDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTypePairDiagrams "article.tex" "fnv1a64:88a754d3fc0cda2f" with GapTypePairDiagrams.vocabulary
