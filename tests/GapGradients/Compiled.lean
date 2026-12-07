import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The gradient of a real function on a real Hilbert space, at a point and within a set.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradients/article.tex --lean tests/GapGradients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradients "article.tex" "fnv1a64:fd138321c2889ad1" with GapGradients.vocabulary
