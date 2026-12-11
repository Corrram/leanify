import GapRelFam2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRelFam2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRelFam2 "article.tex" using GapRelFam2.Proofs
