import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The terminal object of a singleton bounded diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingletonTerminalBoundedDiagrams/article.tex --lean tests/GapSingletonTerminalBoundedDiagrams/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingletonTerminalBoundedDiagrams.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingletonTerminalBoundedDiagrams "article.tex" "fnv1a64:32d86383a981a9a2" with GapSingletonTerminalBoundedDiagrams.vocabulary
