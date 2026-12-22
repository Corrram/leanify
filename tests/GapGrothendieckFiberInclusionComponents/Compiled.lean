import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The constant projection of a Grothendieck fiber inclusion.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckFiberInclusionComponents/article.tex --lean tests/GapGrothendieckFiberInclusionComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckFiberInclusionComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckFiberInclusionComponents "article.tex" "fnv1a64:576e96adea027250" with GapGrothendieckFiberInclusionComponents.vocabulary
