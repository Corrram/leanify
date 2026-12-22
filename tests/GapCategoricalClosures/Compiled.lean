import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Classes of objects and arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoricalClosures/article.tex --lean tests/GapCategoricalClosures/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoricalClosures.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoricalClosures "article.tex" "fnv1a64:4d9e6cf740084948" with GapCategoricalClosures.vocabulary
