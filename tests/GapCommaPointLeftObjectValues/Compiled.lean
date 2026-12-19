import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left component under the comma equivalence over a point.
Regenerate the pin with

    lake exe leanify prepare tests/GapCommaPointLeftObjectValues/article.tex --lean tests/GapCommaPointLeftObjectValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCommaPointLeftObjectValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCommaPointLeftObjectValues "article.tex" "fnv1a64:bb42dd21218c3516" with GapCommaPointLeftObjectValues.vocabulary
