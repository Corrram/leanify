import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Canonical presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapCanonicalDiagramPresentations/article.tex --lean tests/GapCanonicalDiagramPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCanonicalDiagramPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCanonicalDiagramPresentations "article.tex" "fnv1a64:f96db5e3f5c48b7c" with GapCanonicalDiagramPresentations.vocabulary
