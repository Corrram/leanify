import GapUnblockJB1934.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1934.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1934 "article.tex" using GapUnblockJB1934.Proofs
