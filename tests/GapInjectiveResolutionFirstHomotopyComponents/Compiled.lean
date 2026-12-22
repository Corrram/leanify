import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The degree one equation for the chosen null homotopy.
Regenerate the pin with

    lake exe leanify prepare tests/GapInjectiveResolutionFirstHomotopyComponents/article.tex --lean tests/GapInjectiveResolutionFirstHomotopyComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInjectiveResolutionFirstHomotopyComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInjectiveResolutionFirstHomotopyComponents "article.tex" "fnv1a64:0dd06454360b0aa8" with GapInjectiveResolutionFirstHomotopyComponents.vocabulary
