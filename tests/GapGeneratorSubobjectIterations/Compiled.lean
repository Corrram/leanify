import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Iterating subobjects.
Regenerate the pin with

    lake exe leanify prepare tests/GapGeneratorSubobjectIterations/article.tex --lean tests/GapGeneratorSubobjectIterations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGeneratorSubobjectIterations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGeneratorSubobjectIterations "article.tex" "fnv1a64:8b0fe1bade293c0c" with GapGeneratorSubobjectIterations.vocabulary
