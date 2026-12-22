import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bundling a distinct point pair.
Regenerate the pin with

    lake exe leanify prepare tests/GapDistinctPointBundlingValues/article.tex --lean tests/GapDistinctPointBundlingValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDistinctPointBundlingValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDistinctPointBundlingValues "article.tex" "fnv1a64:c300031ce2706a94" with GapDistinctPointBundlingValues.vocabulary
