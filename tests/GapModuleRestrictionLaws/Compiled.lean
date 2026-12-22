import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity, composition and the structure sheaf.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleRestrictionLaws/article.tex --lean tests/GapModuleRestrictionLaws/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleRestrictionLaws.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleRestrictionLaws "article.tex" "fnv1a64:166c501d58110ded" with GapModuleRestrictionLaws.vocabulary
