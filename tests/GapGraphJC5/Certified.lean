import GapGraphJC5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGraphJC5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGraphJC5 "article.tex" using GapGraphJC5.Proofs
