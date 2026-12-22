import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an iterated costructured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapIteratedCostructuredEquivalences/article.tex --lean tests/GapIteratedCostructuredEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIteratedCostructuredEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIteratedCostructuredEquivalences "article.tex" "fnv1a64:40c50c16396b5742" with GapIteratedCostructuredEquivalences.vocabulary
