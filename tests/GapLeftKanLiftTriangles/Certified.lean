import GapLeftKanLiftTriangles.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeftKanLiftTriangles.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeftKanLiftTriangles "article.tex" using GapLeftKanLiftTriangles.Proofs
