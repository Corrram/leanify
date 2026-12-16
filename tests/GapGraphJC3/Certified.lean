import GapGraphJC3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGraphJC3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGraphJC3 "article.tex" using GapGraphJC3.Proofs
