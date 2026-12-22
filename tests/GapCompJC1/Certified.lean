import GapCompJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCompJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCompJC1 "article.tex" using GapCompJC1.Proofs
