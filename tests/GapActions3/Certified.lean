import GapActions3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapActions3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapActions3 "article.tex" using GapActions3.Proofs
