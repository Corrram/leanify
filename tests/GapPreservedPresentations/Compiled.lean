import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Preserving presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapPreservedPresentations/article.tex --lean tests/GapPreservedPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPreservedPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPreservedPresentations "article.tex" "fnv1a64:bfe1be3914129478" with GapPreservedPresentations.vocabulary
