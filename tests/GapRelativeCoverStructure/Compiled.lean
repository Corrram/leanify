import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The maps in an open cover of a relative scheme lie over the base.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelativeCoverStructure/article.tex --lean tests/GapRelativeCoverStructure/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelativeCoverStructure.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelativeCoverStructure "article.tex" "fnv1a64:0e3b88e599b99349" with GapRelativeCoverStructure.vocabulary
