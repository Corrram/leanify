import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A simple subobject of a nonzero Artinian object.
Regenerate the pin with

    lake exe leanify prepare tests/GapSimpleSubobjectWitnesses/article.tex --lean tests/GapSimpleSubobjectWitnesses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSimpleSubobjectWitnesses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSimpleSubobjectWitnesses "article.tex" "fnv1a64:0b1f4509d7712865" with GapSimpleSubobjectWitnesses.vocabulary
