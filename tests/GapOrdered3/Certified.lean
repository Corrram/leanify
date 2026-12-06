import GapOrdered3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOrdered3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOrdered3 "article.tex" using GapOrdered3.Proofs
