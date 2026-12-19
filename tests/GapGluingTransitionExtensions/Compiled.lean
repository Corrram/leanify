import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Triple transitions after filling diagonal intersections.
Regenerate the pin with

    lake exe leanify prepare tests/GapGluingTransitionExtensions/article.tex --lean tests/GapGluingTransitionExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGluingTransitionExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGluingTransitionExtensions "article.tex" "fnv1a64:d4626850fedc35e3" with GapGluingTransitionExtensions.vocabulary
