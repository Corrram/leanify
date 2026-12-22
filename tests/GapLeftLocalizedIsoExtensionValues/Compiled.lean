import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointwise comparison of left extensions with invertible structure maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftLocalizedIsoExtensionValues/article.tex --lean tests/GapLeftLocalizedIsoExtensionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftLocalizedIsoExtensionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftLocalizedIsoExtensionValues "article.tex" "fnv1a64:a1e7a188ab40488b" with GapLeftLocalizedIsoExtensionValues.vocabulary
