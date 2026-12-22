import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition of global section restrictions.
Regenerate the pin with

    lake exe leanify prepare tests/GapGlobalRestrictionComposites/article.tex --lean tests/GapGlobalRestrictionComposites/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGlobalRestrictionComposites.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGlobalRestrictionComposites "article.tex" "fnv1a64:66806bd1ac233229" with GapGlobalRestrictionComposites.vocabulary
