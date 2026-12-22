import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a coslice object from a coproduct algebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnderAlgebraReconstruction/article.tex --lean tests/GapUnderAlgebraReconstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnderAlgebraReconstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnderAlgebraReconstruction "article.tex" "fnv1a64:9e6f43dc94176bff" with GapUnderAlgebraReconstruction.vocabulary
