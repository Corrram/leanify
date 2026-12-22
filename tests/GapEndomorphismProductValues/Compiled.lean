import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplication of categorical endomorphisms reverses composition order.
Regenerate the pin with

    lake exe leanify prepare tests/GapEndomorphismProductValues/article.tex --lean tests/GapEndomorphismProductValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEndomorphismProductValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEndomorphismProductValues "article.tex" "fnv1a64:78926a69f61bfff6" with GapEndomorphismProductValues.vocabulary
