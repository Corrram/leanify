import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a natural transformation on a disjoint union.
Regenerate the pin with

    lake exe leanify prepare tests/GapSigmaTransformationComponents/article.tex --lean tests/GapSigmaTransformationComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSigmaTransformationComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSigmaTransformationComponents "article.tex" "fnv1a64:41f7e4925974dc1e" with GapSigmaTransformationComponents.vocabulary
