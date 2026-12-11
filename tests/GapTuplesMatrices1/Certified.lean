import GapTuplesMatrices1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTuplesMatrices1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTuplesMatrices1 "article.tex" using GapTuplesMatrices1.Proofs
