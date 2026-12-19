import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unique map into the identity of a slice category.
Regenerate the pin with

    lake exe leanify prepare tests/GapTerminalSliceIdentityValues/article.tex --lean tests/GapTerminalSliceIdentityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTerminalSliceIdentityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTerminalSliceIdentityValues "article.tex" "fnv1a64:cf4905e348c39354" with GapTerminalSliceIdentityValues.vocabulary
