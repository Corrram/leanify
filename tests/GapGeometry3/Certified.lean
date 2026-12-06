import GapGeometry3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGeometry3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGeometry3 "article.tex" using GapGeometry3.Proofs
