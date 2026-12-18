import GapUnblockJB325.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB325.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB325 "article.tex" using GapUnblockJB325.Proofs
