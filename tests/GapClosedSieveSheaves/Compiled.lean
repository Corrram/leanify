import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Closed sieves determine the topology.
Regenerate the pin with

    lake exe leanify prepare tests/GapClosedSieveSheaves/article.tex --lean tests/GapClosedSieveSheaves/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClosedSieveSheaves.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClosedSieveSheaves "article.tex" "fnv1a64:a8794b0bf103193d" with GapClosedSieveSheaves.vocabulary
