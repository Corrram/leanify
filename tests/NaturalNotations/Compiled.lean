import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of notations with their arguments, signs between two terms, letters with two meanings,
signs with a fixed meaning, conditions of notions, references to conditions, and chains of
statements (docs/writing.md). The findings in `check.txt` stand beside wordings that are read.
After editing the article, run

    lake exe leanify prepare tests/NaturalNotations/article.tex --lean tests/NaturalNotations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and four fields. -/
def NaturalNotations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "realsets", "realfunctions", "calculus"]

#leanify_article NaturalNotations "article.tex" "fnv1a64:147261ccc666cb87" with NaturalNotations.vocabulary
