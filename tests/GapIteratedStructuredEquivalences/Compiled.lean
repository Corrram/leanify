import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an iterated structured arrow.
Regenerate the pin with

    lake exe leanify prepare tests/GapIteratedStructuredEquivalences/article.tex --lean tests/GapIteratedStructuredEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIteratedStructuredEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIteratedStructuredEquivalences "article.tex" "fnv1a64:5bba11462e077df4" with GapIteratedStructuredEquivalences.vocabulary
