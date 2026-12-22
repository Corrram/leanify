import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying arrow of a monoid object isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonObjectIsoComponents/article.tex --lean tests/GapMonObjectIsoComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonObjectIsoComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonObjectIsoComponents "article.tex" "fnv1a64:7bd98e34e59af2ef" with GapMonObjectIsoComponents.vocabulary
