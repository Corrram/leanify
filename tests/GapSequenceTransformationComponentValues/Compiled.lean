import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a natural transformation of sequences.
Regenerate the pin with

    lake exe leanify prepare tests/GapSequenceTransformationComponentValues/article.tex --lean tests/GapSequenceTransformationComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSequenceTransformationComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSequenceTransformationComponentValues "article.tex" "fnv1a64:aee3327bc2296163" with GapSequenceTransformationComponentValues.vocabulary
