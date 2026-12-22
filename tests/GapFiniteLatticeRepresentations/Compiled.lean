import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Birkhoff representations of finite lattices.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteLatticeRepresentations/article.tex --lean tests/GapFiniteLatticeRepresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteLatticeRepresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteLatticeRepresentations "article.tex" "fnv1a64:8b82cd0b6561cdce" with GapFiniteLatticeRepresentations.vocabulary
