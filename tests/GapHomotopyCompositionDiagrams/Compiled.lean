import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homotopies with identity endpoints.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomotopyCompositionDiagrams/article.tex --lean tests/GapHomotopyCompositionDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomotopyCompositionDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomotopyCompositionDiagrams "article.tex" "fnv1a64:636491b4ed0e412f" with GapHomotopyCompositionDiagrams.vocabulary
