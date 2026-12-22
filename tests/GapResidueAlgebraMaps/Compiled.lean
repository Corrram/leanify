import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reduction of endomorphisms of a local algebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapResidueAlgebraMaps/article.tex --lean tests/GapResidueAlgebraMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapResidueAlgebraMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapResidueAlgebraMaps "article.tex" "fnv1a64:11383f1044d7aaf7" with GapResidueAlgebraMaps.vocabulary
