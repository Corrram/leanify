import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The uniqueness isomorphism for extension by a terminal object.
Regenerate the pin with

    lake exe leanify prepare tests/GapTerminalExtensionUniquenessValues/article.tex --lean tests/GapTerminalExtensionUniquenessValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTerminalExtensionUniquenessValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTerminalExtensionUniquenessValues "article.tex" "fnv1a64:ce4ef90520f35ef3" with GapTerminalExtensionUniquenessValues.vocabulary
