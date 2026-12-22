import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapCategoricalModules/article.tex --lean tests/GapCategoricalModules/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCategoricalModules.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCategoricalModules "article.tex" "fnv1a64:00ef9a1c0f9d0d5f" with GapCategoricalModules.vocabulary
