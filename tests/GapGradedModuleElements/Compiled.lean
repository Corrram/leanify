import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Graded module elements and decompositions.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedModuleElements/article.tex --lean tests/GapGradedModuleElements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedModuleElements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedModuleElements "article.tex" "fnv1a64:453fb4f194256ffa" with GapGradedModuleElements.vocabulary
