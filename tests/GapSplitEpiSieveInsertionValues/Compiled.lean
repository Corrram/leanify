import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of sieves along a split epimorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapSplitEpiSieveInsertionValues/article.tex --lean tests/GapSplitEpiSieveInsertionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSplitEpiSieveInsertionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSplitEpiSieveInsertionValues "article.tex" "fnv1a64:486619ce3053df30" with GapSplitEpiSieveInsertionValues.vocabulary
