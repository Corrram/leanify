import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`), segment C: properties of subsets and points of a space (discrete,
separable, countably and sequentially compact, constructible, generic points, path components),
notions of subsets, and properties of maps between spaces (continuity within a set,
semicontinuity, covering maps, dense and coinducing maps).
Regenerate the pin with

    lake exe leanify prepare tests/GapAnalysis/article.tex --lean tests/GapAnalysis/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAnalysis.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAnalysis "article.tex" "fnv1a64:95e1da81357951d3" with GapAnalysis.vocabulary
