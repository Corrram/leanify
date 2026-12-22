import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Source of a parallel result.
Regenerate the pin with

    lake exe leanify prepare tests/GapParallelWitnesses/article.tex --lean tests/GapParallelWitnesses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapParallelWitnesses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapParallelWitnesses "article.tex" "fnv1a64:a5d4835e10cc0647" with GapParallelWitnesses.vocabulary
