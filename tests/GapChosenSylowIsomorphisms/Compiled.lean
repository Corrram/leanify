import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Choice of conjugation isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapChosenSylowIsomorphisms/article.tex --lean tests/GapChosenSylowIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChosenSylowIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChosenSylowIsomorphisms "article.tex" "fnv1a64:f97df2240d47ea10" with GapChosenSylowIsomorphisms.vocabulary
