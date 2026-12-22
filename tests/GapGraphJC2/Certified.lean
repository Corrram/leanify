import GapGraphJC2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGraphJC2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGraphJC2 "article.tex" using GapGraphJC2.Proofs
