import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The legs of an extended ind presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapIndExtensionLegs/article.tex --lean tests/GapIndExtensionLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIndExtensionLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIndExtensionLegs "article.tex" "fnv1a64:ea9d346c43c52ab5" with GapIndExtensionLegs.vocabulary
