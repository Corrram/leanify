import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Algebra extensions, generators and homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraExtensions/article.tex --lean tests/GapAlgebraExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraExtensions "article.tex" "fnv1a64:24ae73b32c8451f9" with GapAlgebraExtensions.vocabulary
