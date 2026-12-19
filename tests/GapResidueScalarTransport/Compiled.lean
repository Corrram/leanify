import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Residue field automorphisms over the base residue field.
Regenerate the pin with

    lake exe leanify prepare tests/GapResidueScalarTransport/article.tex --lean tests/GapResidueScalarTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapResidueScalarTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapResidueScalarTransport "article.tex" "fnv1a64:8024049998828667" with GapResidueScalarTransport.vocabulary
