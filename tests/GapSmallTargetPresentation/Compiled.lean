import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting the universal property.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmallTargetPresentation/article.tex --lean tests/GapSmallTargetPresentation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmallTargetPresentation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmallTargetPresentation "article.tex" "fnv1a64:edeeafb7970c5569" with GapSmallTargetPresentation.vocabulary
