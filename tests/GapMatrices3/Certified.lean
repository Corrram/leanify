import GapMatrices3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMatrices3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMatrices3 "article.tex" using GapMatrices3.Proofs
