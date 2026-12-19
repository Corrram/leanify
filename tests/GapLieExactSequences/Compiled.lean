import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Kernels and ranges in Lie algebra extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapLieExactSequences/article.tex --lean tests/GapLieExactSequences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLieExactSequences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLieExactSequences "article.tex" "fnv1a64:3ac84734b9203b01" with GapLieExactSequences.vocabulary
