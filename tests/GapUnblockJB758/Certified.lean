import GapUnblockJB758.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB758.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB758 "article.tex" using GapUnblockJB758.Proofs
