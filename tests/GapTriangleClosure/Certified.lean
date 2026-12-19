import GapTriangleClosure.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTriangleClosure.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTriangleClosure "article.tex" using GapTriangleClosure.Proofs
