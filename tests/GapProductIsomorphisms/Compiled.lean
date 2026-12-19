import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Isomorphisms between products.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductIsomorphisms/article.tex --lean tests/GapProductIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductIsomorphisms "article.tex" "fnv1a64:3eb30275ab517242" with GapProductIsomorphisms.vocabulary
