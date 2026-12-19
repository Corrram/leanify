import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal homomorphism from a ring of fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapOreUniversalHomomorphisms/article.tex --lean tests/GapOreUniversalHomomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOreUniversalHomomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOreUniversalHomomorphisms "article.tex" "fnv1a64:4a04ca8781b3679e" with GapOreUniversalHomomorphisms.vocabulary
