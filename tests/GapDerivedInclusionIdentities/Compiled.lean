import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inclusions of bounded derived categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapDerivedInclusionIdentities/article.tex --lean tests/GapDerivedInclusionIdentities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDerivedInclusionIdentities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDerivedInclusionIdentities "article.tex" "fnv1a64:6f769e41368c2ddc" with GapDerivedInclusionIdentities.vocabulary
