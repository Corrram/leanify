import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending a finite family.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtendedFiniteFans/article.tex --lean tests/GapExtendedFiniteFans/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtendedFiniteFans.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtendedFiniteFans "article.tex" "fnv1a64:06edf4905dbc27e1" with GapExtendedFiniteFans.vocabulary
