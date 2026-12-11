import GapRelFam1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRelFam1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRelFam1 "article.tex" using GapRelFam1.Proofs
