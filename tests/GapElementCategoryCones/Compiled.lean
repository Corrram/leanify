import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Limits in categories of elements.
Regenerate the pin with

    lake exe leanify prepare tests/GapElementCategoryCones/article.tex --lean tests/GapElementCategoryCones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapElementCategoryCones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapElementCategoryCones "article.tex" "fnv1a64:eaa0a5d28f5a184b" with GapElementCategoryCones.vocabulary
