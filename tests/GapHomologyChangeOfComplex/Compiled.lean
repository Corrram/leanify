import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Induced isomorphisms on homology.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomologyChangeOfComplex/article.tex --lean tests/GapHomologyChangeOfComplex/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomologyChangeOfComplex.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomologyChangeOfComplex "article.tex" "fnv1a64:098f4ad164469168" with GapHomologyChangeOfComplex.vocabulary
