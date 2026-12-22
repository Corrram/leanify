import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Actions on topological modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapTopologicalRepresentationActions/article.tex --lean tests/GapTopologicalRepresentationActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTopologicalRepresentationActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTopologicalRepresentationActions "article.tex" "fnv1a64:a4cf6f8e19ffe706" with GapTopologicalRepresentationActions.vocabulary
