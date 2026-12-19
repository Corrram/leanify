import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the extension map along a dense subsite.
Regenerate the pin with

    lake exe leanify prepare tests/GapDenseHypercoverExtensionRestrictions/article.tex --lean tests/GapDenseHypercoverExtensionRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDenseHypercoverExtensionRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDenseHypercoverExtensionRestrictions "article.tex" "fnv1a64:2fa58978e3b7db3b" with GapDenseHypercoverExtensionRestrictions.vocabulary
