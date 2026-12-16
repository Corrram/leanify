import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, the tail, batch JC3): filter bases, the closed elements of an adjoint pair, nuclei and sublocales of a frame.
Regenerate the pin with

    lake exe leanify prepare tests/GapNucleusJC1/article.tex --lean tests/GapNucleusJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNucleusJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNucleusJC1 "article.tex" "fnv1a64:613b073458562e27" with GapNucleusJC1.vocabulary
