import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Returning to generators.
Regenerate the pin with

    lake exe leanify prepare tests/GapMagmaExtensionRestrictions/article.tex --lean tests/GapMagmaExtensionRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMagmaExtensionRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMagmaExtensionRestrictions "article.tex" "fnv1a64:c727ac928684320f" with GapMagmaExtensionRestrictions.vocabulary
