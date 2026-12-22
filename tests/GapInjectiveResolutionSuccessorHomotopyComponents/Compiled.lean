import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending a homotopy equation by one degree.
Regenerate the pin with

    lake exe leanify prepare tests/GapInjectiveResolutionSuccessorHomotopyComponents/article.tex --lean tests/GapInjectiveResolutionSuccessorHomotopyComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInjectiveResolutionSuccessorHomotopyComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInjectiveResolutionSuccessorHomotopyComponents "article.tex" "fnv1a64:535c2ecb2a7b19e1" with GapInjectiveResolutionSuccessorHomotopyComponents.vocabulary
