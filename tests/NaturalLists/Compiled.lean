import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the lists of words and names that several readings share: the verbs with which a second
statement begins, the letters that can be names, the entries of a list, and the index of a name
(docs/writing.md, "Natural wordings"). After editing the article, run

    lake exe leanify prepare tests/NaturalLists/article.tex --lean tests/NaturalLists/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and five fields. -/
def NaturalLists.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "arithmetic", "complex", "realsets", "realfunctions"]

#leanify_article NaturalLists "article.tex" "fnv1a64:2c7229e3d45cd6f8" with NaturalLists.vocabulary
