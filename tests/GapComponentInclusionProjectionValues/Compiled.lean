import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component index under the inclusion into the decomposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapComponentInclusionProjectionValues/article.tex --lean tests/GapComponentInclusionProjectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComponentInclusionProjectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComponentInclusionProjectionValues "article.tex" "fnv1a64:f5c1725f3ed76207" with GapComponentInclusionProjectionValues.vocabulary
