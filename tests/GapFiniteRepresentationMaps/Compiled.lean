import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite representation morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteRepresentationMaps/article.tex --lean tests/GapFiniteRepresentationMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteRepresentationMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteRepresentationMaps "article.tex" "fnv1a64:f4a57c3a3cefe823" with GapFiniteRepresentationMaps.vocabulary
