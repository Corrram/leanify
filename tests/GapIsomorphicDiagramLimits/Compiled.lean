import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Limits and colimits of naturally isomorphic diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapIsomorphicDiagramLimits/article.tex --lean tests/GapIsomorphicDiagramLimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIsomorphicDiagramLimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIsomorphicDiagramLimits "article.tex" "fnv1a64:9b5f3f2787242c8e" with GapIsomorphicDiagramLimits.vocabulary
