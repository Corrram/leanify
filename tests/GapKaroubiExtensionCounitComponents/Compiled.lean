import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The counit comparison for Karoubi extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaroubiExtensionCounitComponents/article.tex --lean tests/GapKaroubiExtensionCounitComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaroubiExtensionCounitComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaroubiExtensionCounitComponents "article.tex" "fnv1a64:1f40640a7939b752" with GapKaroubiExtensionCounitComponents.vocabulary
