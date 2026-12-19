import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two additive realizations of a hom group.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdditiveYonedaGroups/article.tex --lean tests/GapAdditiveYonedaGroups/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdditiveYonedaGroups.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdditiveYonedaGroups "article.tex" "fnv1a64:fe3f5b4ce9ae9475" with GapAdditiveYonedaGroups.vocabulary
