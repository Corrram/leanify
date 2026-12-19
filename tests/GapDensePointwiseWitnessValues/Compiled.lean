import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness of the canonical density presentation at an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapDensePointwiseWitnessValues/article.tex --lean tests/GapDensePointwiseWitnessValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDensePointwiseWitnessValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDensePointwiseWitnessValues "article.tex" "fnv1a64:5ab25e4e34d3bf5a" with GapDensePointwiseWitnessValues.vocabulary
