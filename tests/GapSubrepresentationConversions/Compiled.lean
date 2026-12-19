import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Submodules and restricted representations.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubrepresentationConversions/article.tex --lean tests/GapSubrepresentationConversions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubrepresentationConversions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubrepresentationConversions "article.tex" "fnv1a64:cc36d5bd9ecd9c0c" with GapSubrepresentationConversions.vocabulary
