import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functors into a codiscrete category.
Regenerate the pin with

    lake exe leanify prepare tests/GapCodiscreteObjectFunctions/article.tex --lean tests/GapCodiscreteObjectFunctions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCodiscreteObjectFunctions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCodiscreteObjectFunctions "article.tex" "fnv1a64:8fb7eddb7b324529" with GapCodiscreteObjectFunctions.vocabulary
