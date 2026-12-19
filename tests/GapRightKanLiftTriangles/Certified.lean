import GapRightKanLiftTriangles.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRightKanLiftTriangles.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRightKanLiftTriangles "article.tex" using GapRightKanLiftTriangles.Proofs
