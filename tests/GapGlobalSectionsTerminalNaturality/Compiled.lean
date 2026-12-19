import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of global sections evaluated at a terminal object.
Regenerate the pin with

    lake exe leanify prepare tests/GapGlobalSectionsTerminalNaturality/article.tex --lean tests/GapGlobalSectionsTerminalNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGlobalSectionsTerminalNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGlobalSectionsTerminalNaturality "article.tex" "fnv1a64:87c4effde70d00c1" with GapGlobalSectionsTerminalNaturality.vocabulary
