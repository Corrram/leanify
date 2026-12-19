import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restrictions of linear functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapLinearExtensionRestrictions/article.tex --lean tests/GapLinearExtensionRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLinearExtensionRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLinearExtensionRestrictions "article.tex" "fnv1a64:a2f7b0cfc535f03d" with GapLinearExtensionRestrictions.vocabulary
