import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The finest topology for a family of presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapFinestPresheafTopologies/article.tex --lean tests/GapFinestPresheafTopologies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFinestPresheafTopologies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFinestPresheafTopologies "article.tex" "fnv1a64:f28c9eb09acc5e3b" with GapFinestPresheafTopologies.vocabulary
