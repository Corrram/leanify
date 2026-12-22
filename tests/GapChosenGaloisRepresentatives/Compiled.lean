import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Canonical choices for Galois connections.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenGaloisRepresentatives/article.tex --lean tests/GapChosenGaloisRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenGaloisRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenGaloisRepresentatives "article.tex" "fnv1a64:4d38eebad1270293" with GapChosenGaloisRepresentatives.vocabulary
