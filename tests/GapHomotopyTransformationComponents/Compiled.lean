import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Natural transformations of additive endofunctors.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomotopyTransformationComponents/article.tex --lean tests/GapHomotopyTransformationComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomotopyTransformationComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomotopyTransformationComponents "article.tex" "fnv1a64:012f73f4a7ee29df" with GapHomotopyTransformationComponents.vocabulary
