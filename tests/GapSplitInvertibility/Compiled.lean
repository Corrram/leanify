import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Invertibility along a split embedding.
Regenerate the pin with

    lake exe leanify prepare tests/GapSplitInvertibility/article.tex --lean tests/GapSplitInvertibility/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSplitInvertibility.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSplitInvertibility "article.tex" "fnv1a64:4b7ebb15b371a692" with GapSplitInvertibility.vocabulary
