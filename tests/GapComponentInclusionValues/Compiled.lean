import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inclusion of a connected component on arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapComponentInclusionValues/article.tex --lean tests/GapComponentInclusionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComponentInclusionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComponentInclusionValues "article.tex" "fnv1a64:96d3df697ddbb371" with GapComponentInclusionValues.vocabulary
