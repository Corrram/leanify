import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finite sections on profinite spaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapFullFiniteSections/article.tex --lean tests/GapFullFiniteSections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFullFiniteSections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFullFiniteSections "article.tex" "fnv1a64:a84757589be0eee0" with GapFullFiniteSections.vocabulary
