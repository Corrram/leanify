import GapGraphJC4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGraphJC4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGraphJC4 "article.tex" using GapGraphJC4.Proofs
