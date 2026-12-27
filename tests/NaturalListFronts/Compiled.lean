import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the items of a list behind a sentence that is not read (docs/writing.md, "The items of a
list"). They may be conditions, parts of a definition, cases or alternatives, and none of them
becomes a claim: `check.txt` has a finding for each that states something. The items behind words
that announce statements, and those behind a sentence that has nothing to do with the list, are
read. After editing the article, run

    lake exe leanify prepare tests/NaturalListFronts/article.tex --lean tests/NaturalListFronts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and four fields. -/
def NaturalListFronts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "realsets", "realfunctions", "vectors"]

#leanify_article NaturalListFronts "article.tex" "fnv1a64:a4f0a0ede9de39df" with NaturalListFronts.vocabulary
