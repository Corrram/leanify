import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Acting on representatives of pseudoelements.
Regenerate the pin with

    lake exe leanify prepare tests/GapPseudoelementRepresentatives/article.tex --lean tests/GapPseudoelementRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPseudoelementRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPseudoelementRepresentatives "article.tex" "fnv1a64:44c5c28f3c60411d" with GapPseudoelementRepresentatives.vocabulary
