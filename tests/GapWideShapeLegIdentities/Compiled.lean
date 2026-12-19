import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An index for the legs of a wide pullback and a wide pushout.
Regenerate the pin with

    lake exe leanify prepare tests/GapWideShapeLegIdentities/article.tex --lean tests/GapWideShapeLegIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWideShapeLegIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWideShapeLegIdentities "article.tex" "fnv1a64:3fd98cf1669eabc5" with GapWideShapeLegIdentities.vocabulary
