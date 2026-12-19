import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Degreewise splittings of cochain sequences.
Regenerate the pin with

    lake exe leanify prepare tests/GapDegreewiseConeSplittings/article.tex --lean tests/GapDegreewiseConeSplittings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDegreewiseConeSplittings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDegreewiseConeSplittings "article.tex" "fnv1a64:30c96d17b075ad23" with GapDegreewiseConeSplittings.vocabulary
