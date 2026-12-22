import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pulling back module characters.
Regenerate the pin with

    lake exe leanify prepare tests/GapPullingBackModuleCharacters/article.tex --lean tests/GapPullingBackModuleCharacters/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPullingBackModuleCharacters.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPullingBackModuleCharacters "article.tex" "fnv1a64:67deafd3b7b573b8" with GapPullingBackModuleCharacters.vocabulary
