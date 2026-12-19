import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The restriction comparison for Karoubi extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaroubiExtensionRestrictionComponents/article.tex --lean tests/GapKaroubiExtensionRestrictionComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaroubiExtensionRestrictionComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaroubiExtensionRestrictionComponents "article.tex" "fnv1a64:a712967027e0dba5" with GapKaroubiExtensionRestrictionComponents.vocabulary
