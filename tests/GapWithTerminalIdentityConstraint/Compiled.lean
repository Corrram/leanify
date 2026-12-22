import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity constraint for adjoining terminal objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapWithTerminalIdentityConstraint/article.tex --lean tests/GapWithTerminalIdentityConstraint/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWithTerminalIdentityConstraint.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWithTerminalIdentityConstraint "article.tex" "fnv1a64:83df211d8a2020e4" with GapWithTerminalIdentityConstraint.vocabulary
