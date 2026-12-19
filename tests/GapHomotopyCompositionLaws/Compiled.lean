import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composing and reversing homotopies.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomotopyCompositionLaws/article.tex --lean tests/GapHomotopyCompositionLaws/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomotopyCompositionLaws.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomotopyCompositionLaws "article.tex" "fnv1a64:602461ee2635012a" with GapHomotopyCompositionLaws.vocabulary
