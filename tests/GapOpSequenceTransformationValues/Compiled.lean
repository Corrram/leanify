import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a natural transformation of inverse sequences.
Regenerate the pin with

    lake exe leanify prepare tests/GapOpSequenceTransformationValues/article.tex --lean tests/GapOpSequenceTransformationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOpSequenceTransformationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOpSequenceTransformationValues "article.tex" "fnv1a64:07c5c0f9bf886fc4" with GapOpSequenceTransformationValues.vocabulary
