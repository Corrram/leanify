import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending a comparison on representables.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaExtensionLegs/article.tex --lean tests/GapYonedaExtensionLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaExtensionLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaExtensionLegs "article.tex" "fnv1a64:ce670781406a5a45" with GapYonedaExtensionLegs.vocabulary
