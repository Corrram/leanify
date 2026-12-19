import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Automorphisms of a representation.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentationAutomorphisms/article.tex --lean tests/GapRepresentationAutomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentationAutomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentationAutomorphisms "article.tex" "fnv1a64:2d1cb7392ef562fa" with GapRepresentationAutomorphisms.vocabulary
