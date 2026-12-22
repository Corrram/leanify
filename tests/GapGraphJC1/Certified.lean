import GapGraphJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGraphJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGraphJC1 "article.tex" using GapGraphJC1.Proofs
