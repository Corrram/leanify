import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The selected object of a nonempty class.
Regenerate the pin with

    lake exe leanify prepare tests/GapNonemptyObjectSelections/article.tex --lean tests/GapNonemptyObjectSelections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNonemptyObjectSelections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNonemptyObjectSelections "article.tex" "fnv1a64:2928942f14dfc317" with GapNonemptyObjectSelections.vocabulary
