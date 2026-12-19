import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The second endpoint identity for a path object.
Regenerate the pin with

    lake exe leanify prepare tests/GapConstantPathEndpoint/article.tex --lean tests/GapConstantPathEndpoint/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConstantPathEndpoint.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConstantPathEndpoint "article.tex" "fnv1a64:f7b627c26220d1f7" with GapConstantPathEndpoint.vocabulary
