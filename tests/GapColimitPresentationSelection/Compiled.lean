import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The legs of a reindexed colimit presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapColimitPresentationSelection/article.tex --lean tests/GapColimitPresentationSelection/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapColimitPresentationSelection.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapColimitPresentationSelection "article.tex" "fnv1a64:cb557439221fe6e6" with GapColimitPresentationSelection.vocabulary
