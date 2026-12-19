import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality on a chosen limit in the strict closure of an object class.
Regenerate the pin with

    lake exe leanify prepare tests/GapLimitClosureImage/article.tex --lean tests/GapLimitClosureImage/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLimitClosureImage.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLimitClosureImage "article.tex" "fnv1a64:75993f296fbcb741" with GapLimitClosureImage.vocabulary
