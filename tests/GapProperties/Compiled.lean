import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Constants that need a property of the type (a domain, a nonempty set, a well-founded order), read where the sentence states it.
Regenerate the pin with

    lake exe leanify prepare tests/GapProperties/article.tex --lean tests/GapProperties/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProperties.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProperties "article.tex" "fnv1a64:9a5da4994b05f026" with GapProperties.vocabulary
