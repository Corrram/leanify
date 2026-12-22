import GapPrelaxCompositeCells.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPrelaxCompositeCells.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPrelaxCompositeCells "article.tex" using GapPrelaxCompositeCells.Proofs
