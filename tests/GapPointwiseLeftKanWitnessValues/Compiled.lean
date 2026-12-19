import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointwise universality of a left Kan extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointwiseLeftKanWitnessValues/article.tex --lean tests/GapPointwiseLeftKanWitnessValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointwiseLeftKanWitnessValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointwiseLeftKanWitnessValues "article.tex" "fnv1a64:c5d995cc2a68f4ff" with GapPointwiseLeftKanWitnessValues.vocabulary
