import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component of the comparison between successive changes of costructured arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapCostructuredDoubleComposition/article.tex --lean tests/GapCostructuredDoubleComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCostructuredDoubleComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCostructuredDoubleComposition "article.tex" "fnv1a64:633d3f70b874c221" with GapCostructuredDoubleComposition.vocabulary
