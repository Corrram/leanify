import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Preservation of the counit by a comonoid morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalComonoidCounit/article.tex --lean tests/GapInternalComonoidCounit/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalComonoidCounit.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalComonoidCounit "article.tex" "fnv1a64:51662b129282deca" with GapInternalComonoidCounit.vocabulary
