import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting a functor along the Karoubi inclusion.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaroubiExtensionRestriction/article.tex --lean tests/GapKaroubiExtensionRestriction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaroubiExtensionRestriction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaroubiExtensionRestriction "article.tex" "fnv1a64:3b4c6592c4842b8a" with GapKaroubiExtensionRestriction.vocabulary
