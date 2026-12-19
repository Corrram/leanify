import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying arrow of an isomorphism of elements.
Regenerate the pin with

    lake exe leanify prepare tests/GapElementIsomorphismValues/article.tex --lean tests/GapElementIsomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapElementIsomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapElementIsomorphismValues "article.tex" "fnv1a64:68f007f18f18510e" with GapElementIsomorphismValues.vocabulary
