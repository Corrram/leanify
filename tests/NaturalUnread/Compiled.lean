import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of what sentences that are not read say of symbols, letters and words (docs/writing.md,
"Letters that nothing introduces"). From such a sentence on, its symbol, letter or word is one of
the article: a later sentence is not read with the usual meaning, or with an earlier one, and the
finding in `check.txt` quotes the sentence. After editing the article, run

    lake exe leanify prepare tests/NaturalUnread/article.tex --lean tests/NaturalUnread/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and five fields. -/
def NaturalUnread.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "realsets", "realfunctions", "calculus", "types"]

#leanify_article NaturalUnread "article.tex" "fnv1a64:b59307b2f04d7546" with NaturalUnread.vocabulary
