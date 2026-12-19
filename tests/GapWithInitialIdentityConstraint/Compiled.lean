import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity constraint for adjoining initial objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapWithInitialIdentityConstraint/article.tex --lean tests/GapWithInitialIdentityConstraint/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWithInitialIdentityConstraint.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWithInitialIdentityConstraint "article.tex" "fnv1a64:6f8e7ab56e01bbfc" with GapWithInitialIdentityConstraint.vocabulary
