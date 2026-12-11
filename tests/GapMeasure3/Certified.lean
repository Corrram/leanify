import GapMeasure3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMeasure3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMeasure3 "article.tex" using GapMeasure3.Proofs
