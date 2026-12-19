import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bounded directed families.
Regenerate the pin with

    lake exe leanify prepare tests/GapConditionalDirectedBounds/article.tex --lean tests/GapConditionalDirectedBounds/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConditionalDirectedBounds.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConditionalDirectedBounds "article.tex" "fnv1a64:7fda8f5a6fd823a3" with GapConditionalDirectedBounds.vocabulary
