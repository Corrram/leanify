import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Assembling an isomorphism of descent data.
Regenerate the pin with

    lake exe leanify prepare tests/GapDescentIsomorphismComponents/article.tex --lean tests/GapDescentIsomorphismComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDescentIsomorphismComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDescentIsomorphismComponents "article.tex" "fnv1a64:8c44efe37c80e4cc" with GapDescentIsomorphismComponents.vocabulary
