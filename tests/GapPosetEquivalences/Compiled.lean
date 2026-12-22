import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivalences of partially ordered sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapPosetEquivalences/article.tex --lean tests/GapPosetEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPosetEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPosetEquivalences "article.tex" "fnv1a64:45736854dc76fb99" with GapPosetEquivalences.vocabulary
