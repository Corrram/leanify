import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Isomorphisms in the category of sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetIsomorphisms/article.tex --lean tests/GapSetIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetIsomorphisms "article.tex" "fnv1a64:d6dc9ee374f134a0" with GapSetIsomorphisms.vocabulary
