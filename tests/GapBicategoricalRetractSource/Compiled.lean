import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The source retraction of a retract of arrows in a bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoricalRetractSource/article.tex --lean tests/GapBicategoricalRetractSource/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoricalRetractSource.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoricalRetractSource "article.tex" "fnv1a64:b5e71f474da685d4" with GapBicategoricalRetractSource.vocabulary
