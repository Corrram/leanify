import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Residues and complemented elements.
Regenerate the pin with

    lake exe leanify prepare tests/GapCanonicalImages/article.tex --lean tests/GapCanonicalImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCanonicalImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCanonicalImages "article.tex" "fnv1a64:9d8a99631efd1552" with GapCanonicalImages.vocabulary
