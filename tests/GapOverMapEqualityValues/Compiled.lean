import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The comparison between restricted slice maps along equal arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapOverMapEqualityValues/article.tex --lean tests/GapOverMapEqualityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOverMapEqualityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOverMapEqualityValues "article.tex" "fnv1a64:2c00edd3bba4b88a" with GapOverMapEqualityValues.vocabulary
