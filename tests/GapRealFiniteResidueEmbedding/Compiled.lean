import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Embedding real scalars into the residue field.
Regenerate the pin with

    lake exe leanify prepare tests/GapRealFiniteResidueEmbedding/article.tex --lean tests/GapRealFiniteResidueEmbedding/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRealFiniteResidueEmbedding.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRealFiniteResidueEmbedding "article.tex" "fnv1a64:d0b876d43fc1a7b5" with GapRealFiniteResidueEmbedding.vocabulary
