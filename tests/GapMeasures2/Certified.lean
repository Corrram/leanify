import GapMeasures2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMeasures2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMeasures2 "article.tex" using GapMeasures2.Proofs
