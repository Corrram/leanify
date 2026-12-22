import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending a family of arrows natural on generating edges.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuiverPathTransformationValues/article.tex --lean tests/GapQuiverPathTransformationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuiverPathTransformationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuiverPathTransformationValues "article.tex" "fnv1a64:bec6340838e4aae8" with GapQuiverPathTransformationValues.vocabulary
