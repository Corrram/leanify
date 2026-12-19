import GapMatroidGroundSums.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMatroidGroundSums.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMatroidGroundSums "article.tex" using GapMatroidGroundSums.Proofs
