import GapUnblockJB1926.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1926.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1926 "article.tex" using GapUnblockJB1926.Proofs
