import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation at zero of a family of homotopies relative to a subcomplex.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelativeSimplicialEndpoint/article.tex --lean tests/GapRelativeSimplicialEndpoint/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelativeSimplicialEndpoint.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelativeSimplicialEndpoint "article.tex" "fnv1a64:7ffa664678d96c35" with GapRelativeSimplicialEndpoint.vocabulary
