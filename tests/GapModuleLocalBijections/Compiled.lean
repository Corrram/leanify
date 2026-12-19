import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Local bijections of module presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleLocalBijections/article.tex --lean tests/GapModuleLocalBijections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleLocalBijections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleLocalBijections "article.tex" "fnv1a64:739e769e5e31ed3e" with GapModuleLocalBijections.vocabulary
