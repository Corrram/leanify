import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction to the first face of a simplicial homotopy.
Regenerate the pin with

    lake exe leanify prepare tests/GapSimplicialHomotopyBoundary/article.tex --lean tests/GapSimplicialHomotopyBoundary/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSimplicialHomotopyBoundary.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSimplicialHomotopyBoundary "article.tex" "fnv1a64:09f361b867a9ea3c" with GapSimplicialHomotopyBoundary.vocabulary
