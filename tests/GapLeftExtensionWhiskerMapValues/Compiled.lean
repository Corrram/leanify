import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Whiskering compatible maps of left extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionWhiskerMapValues/article.tex --lean tests/GapLeftExtensionWhiskerMapValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionWhiskerMapValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionWhiskerMapValues "article.tex" "fnv1a64:5e46af96f358558c" with GapLeftExtensionWhiskerMapValues.vocabulary
