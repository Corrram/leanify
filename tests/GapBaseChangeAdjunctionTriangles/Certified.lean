import GapBaseChangeAdjunctionTriangles.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBaseChangeAdjunctionTriangles.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBaseChangeAdjunctionTriangles "article.tex" using GapBaseChangeAdjunctionTriangles.Proofs
