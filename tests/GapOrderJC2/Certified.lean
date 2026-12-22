import GapOrderJC2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOrderJC2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOrderJC2 "article.tex" using GapOrderJC2.Proofs
