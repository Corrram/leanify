import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Substitution into a presieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapSieveSubstitution/article.tex --lean tests/GapSieveSubstitution/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSieveSubstitution.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSieveSubstitution "article.tex" "fnv1a64:255090591bbdbdff" with GapSieveSubstitution.vocabulary
