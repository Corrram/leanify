import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Values along a valuative extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapValuativeExtensionValues/article.tex --lean tests/GapValuativeExtensionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapValuativeExtensionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapValuativeExtensionValues "article.tex" "fnv1a64:1b1ae5fff3659da2" with GapValuativeExtensionValues.vocabulary
