import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of subalgebras and submodules.
Regenerate the pin with

    lake exe leanify prepare tests/GapBaseChangeElements/article.tex --lean tests/GapBaseChangeElements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBaseChangeElements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBaseChangeElements "article.tex" "fnv1a64:aec6879e76a22d79" with GapBaseChangeElements.vocabulary
