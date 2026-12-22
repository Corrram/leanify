import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullback and pushforward of sheaves of modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleTransposition/article.tex --lean tests/GapModuleTransposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleTransposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleTransposition "article.tex" "fnv1a64:8a943f505cad4326" with GapModuleTransposition.vocabulary
