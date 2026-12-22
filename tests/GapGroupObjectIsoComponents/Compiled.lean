import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forward map of a group object isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupObjectIsoComponents/article.tex --lean tests/GapGroupObjectIsoComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupObjectIsoComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupObjectIsoComponents "article.tex" "fnv1a64:c2ada01db4b8a99b" with GapGroupObjectIsoComponents.vocabulary
