import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullbacks of formal coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalCoproductPullbackLifts/article.tex --lean tests/GapFormalCoproductPullbackLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalCoproductPullbackLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalCoproductPullbackLifts "article.tex" "fnv1a64:07ad15b7427efe82" with GapFormalCoproductPullbackLifts.vocabulary
