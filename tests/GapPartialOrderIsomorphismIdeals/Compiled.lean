import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Values read from an ideal of partial isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartialOrderIsomorphismIdeals/article.tex --lean tests/GapPartialOrderIsomorphismIdeals/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartialOrderIsomorphismIdeals.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartialOrderIsomorphismIdeals "article.tex" "fnv1a64:aadb8c7ce2bfe901" with GapPartialOrderIsomorphismIdeals.vocabulary
