import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Actions of algebra automorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentationAlgebraAutomorphisms/article.tex --lean tests/GapRepresentationAlgebraAutomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentationAlgebraAutomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentationAlgebraAutomorphisms "article.tex" "fnv1a64:ab807319542ad241" with GapRepresentationAlgebraAutomorphisms.vocabulary
