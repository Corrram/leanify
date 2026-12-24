import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the default vocabulary: an article that names no field is read with every field
(`general`, and `math` for an article about copulas, couplings or the unit square), here with
words of `combinatorialgames`, `algorithms` and `relativity`, and with a function on `[0,1]`,
which is an interval there. After editing the article, run

    lake exe leanify prepare tests/Default/article.tex --lean tests/Default/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: every field (`general`), the default. -/
def Default.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["general"]

#leanify_article Default "article.tex" "fnv1a64:8ce35d119a1d98ea" with Default.vocabulary
