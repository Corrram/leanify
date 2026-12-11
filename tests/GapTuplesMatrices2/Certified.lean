import GapTuplesMatrices2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTuplesMatrices2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTuplesMatrices2 "article.tex" using GapTuplesMatrices2.Proofs
