import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naming parameters in a substructure.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubstructuresWithParameters/article.tex --lean tests/GapSubstructuresWithParameters/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubstructuresWithParameters.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubstructuresWithParameters "article.tex" "fnv1a64:d780a6daeaa2e8f9" with GapSubstructuresWithParameters.vocabulary
