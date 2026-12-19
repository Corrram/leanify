import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity maps and homotopies.
Regenerate the pin with

    lake exe leanify prepare tests/GapIdentityComplexHomotopies/article.tex --lean tests/GapIdentityComplexHomotopies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIdentityComplexHomotopies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIdentityComplexHomotopies "article.tex" "fnv1a64:0a00f695b156d99b" with GapIdentityComplexHomotopies.vocabulary
