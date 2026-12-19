import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cosets and cusp orbits.
Regenerate the pin with

    lake exe leanify prepare tests/GapCuspOrbitRepresentatives/article.tex --lean tests/GapCuspOrbitRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCuspOrbitRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCuspOrbitRepresentatives "article.tex" "fnv1a64:7618048d60e773fa" with GapCuspOrbitRepresentatives.vocabulary
