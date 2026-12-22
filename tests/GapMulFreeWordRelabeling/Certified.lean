import GapMulFreeWordRelabeling.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMulFreeWordRelabeling.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMulFreeWordRelabeling "article.tex" using GapMulFreeWordRelabeling.Proofs
