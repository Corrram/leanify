import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting a functor extended to the Karoubi envelope.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaroubiExtensionRestrictionValues/article.tex --lean tests/GapKaroubiExtensionRestrictionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaroubiExtensionRestrictionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaroubiExtensionRestrictionValues "article.tex" "fnv1a64:c70078cf40b2eb29" with GapKaroubiExtensionRestrictionValues.vocabulary
