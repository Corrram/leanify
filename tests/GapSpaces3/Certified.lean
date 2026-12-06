import GapSpaces3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSpaces3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSpaces3 "article.tex" using GapSpaces3.Proofs
