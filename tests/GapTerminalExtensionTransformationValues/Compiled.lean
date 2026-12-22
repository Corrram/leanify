import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A natural transformation extended by a terminal object.
Regenerate the pin with

    lake exe leanify prepare tests/GapTerminalExtensionTransformationValues/article.tex --lean tests/GapTerminalExtensionTransformationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTerminalExtensionTransformationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTerminalExtensionTransformationValues "article.tex" "fnv1a64:066c9890292fed99" with GapTerminalExtensionTransformationValues.vocabulary
