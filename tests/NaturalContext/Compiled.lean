import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of letters that several sentences share (docs/writing.md, "Where a letter holds" and
"Letters that several sentences share"): a phrase or a `Let` that introduces a letter again, the
items of a list, terms of a sequence, assumptions of the running text. Texts whose words do not say
which letter or which condition they mean stand beside them, with the findings in `check.txt`. After
editing the article, run

    lake exe leanify prepare tests/NaturalContext/article.tex --lean tests/NaturalContext/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and six fields. -/
def NaturalContext.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "series", "realsets", "realfunctions", "calculus", "structures"]

#leanify_article NaturalContext "article.tex" "fnv1a64:a9bd126ea1470324" with NaturalContext.vocabulary
