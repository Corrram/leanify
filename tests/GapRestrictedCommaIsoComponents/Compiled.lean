import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a restricted comma isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedCommaIsoComponents/article.tex --lean tests/GapRestrictedCommaIsoComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedCommaIsoComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedCommaIsoComponents "article.tex" "fnv1a64:57146aaf9838a7c1" with GapRestrictedCommaIsoComponents.vocabulary
