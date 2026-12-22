import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Order preserving automorphisms after adjoining zero.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderedZeroExtensions/article.tex --lean tests/GapOrderedZeroExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderedZeroExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderedZeroExtensions "article.tex" "fnv1a64:6f1e5bb4199893c9" with GapOrderedZeroExtensions.vocabulary
