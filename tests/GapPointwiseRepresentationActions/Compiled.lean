import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointwise actions on finitely supported families.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointwiseRepresentationActions/article.tex --lean tests/GapPointwiseRepresentationActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointwiseRepresentationActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointwiseRepresentationActions "article.tex" "fnv1a64:03b944bf350f5f2e" with GapPointwiseRepresentationActions.vocabulary
